import Bloom.PatternForest
import Blooming.PlanInput
import Bloom.Pattern

namespace Bloom.Plan
open Spatial Target Pattern
noncomputable section
variable {n : Nat} {d : Solid (n+16)}

def Kept (d : Solid (n+16)) (u v : Face n) : Prop :=
  ∃ j : Fin (n+16), number u = j.succ ∧ d.tree.parent j = number v

def Cut (d : Solid (n+16)) (x y : V) : Prop :=
  d.vertex x ∧ d.vertex y ∧ x ≠ y ∧ ∃ u v : Face n, u ≠ v ∧
    ¬ Kept d u v ∧ ¬ Kept d v u ∧
    (d.onFace (number u) x ∧ d.onFace (number v) x) ∧
    (d.onFace (number u) y ∧ d.onFace (number v) y)

structure Shape (d : Solid (n+16)) where
  positive : 0 < n
  fixed : d.tree = Pattern.tree n
  locate : Triple n → PointQ
  distinct : ∀ x ∈ vertices n, ∀ y ∈ vertices n, real (locate x) = real (locate y) → x = y
  complete : ∀ p, p ∈ (vertices n).map (real ∘ locate) ↔ d.vertex p
  faces : ∀ x ∈ vertices n, ∀ f : Face n, d.onFace (number f) (real (locate x)) ↔ f ∈ corners x

namespace Shape
variable (s : Shape d)
def points := (vertices n).map s.locate
def atVertex (x : Triple n) := real (s.locate x)

theorem exactList (p : V) : p ∈ s.points.map real ↔ d.vertex p := by
  rw [points,List.map_map,s.complete]

theorem cardinality : s.points.length = 2*n+30 ∧ (s.points.map real).Nodup := by
  refine ⟨by rw [points,List.length_map,vertex_count],?_⟩
  rw [points,List.map_map]
  exact (vertices_nodup n s.positive).map_on (fun x hx y hy e => s.distinct x hx y hy e)

include s in
theorem kept (u v : Face n) : Kept d u v ↔ attaches u v = true := by
  rw [Kept,s.fixed]
  cases u with
  | none =>
    simp [number,attaches]
    intro j h
    exact (Fin.succ_ne_zero _ h.symm).elim
  | some h =>
    change (∃ j : Fin (n+16), (idx h).succ = j.succ ∧ _ ) ↔ _
    simp only [Fin.succ_inj,attaches,decide_eq_true_eq]
    constructor
    · rintro ⟨j,rfl,e⟩
      rw [tree_parent] at e
      simpa using congrArg face e
    · intro e
      exact ⟨idx h,rfl,by rw [tree_parent,e]⟩

theorem cut_iff {x y : Triple n} (hx : x ∈ vertices n) (hy : y ∈ vertices n) :
    Cut d (s.atVertex x) (s.atVertex y) ↔ CutEdge x y := by
  have px : d.vertex (s.atVertex x) := (s.complete _).mp (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have py : d.vertex (s.atVertex y) := (s.complete _).mp (List.mem_map.mpr ⟨y,hy,rfl⟩)
  have eq : s.atVertex x = s.atVertex y ↔ x = y :=
    ⟨s.distinct x hx y hy,congrArg _⟩
  rw [Cut,Ne,eq, and_iff_right px, and_iff_right py]
  simp only [CutEdge,cutStep,hx,hy,true_and,atVertex,s.faces _ hx,s.faces _ hy,
    s.kept,sharing,free,hasPair,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    Bool.not_eq_true]
  constructor <;> aesop

include s in
theorem seven_leaves : (leaves n).Nodup ∧ (leaves n).length = 7 ∧
    ∀ f, Leaf d.tree (number f) ↔ f ∈ leaves n := by
  rw [s.fixed]
  exact seven n

include s in
theorem simple (p : V) (h : d.vertex p) :
    ∃ fs : List (Face n), fs.Nodup ∧ fs.length = 3 ∧
      ∀ f, d.onFace (number f) p ↔ f ∈ fs := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((s.complete p).mpr h)
  exact ⟨corners x,Pattern.simple hx s.positive,rfl,s.faces x hx⟩

include s in
theorem path (p q : V) (hp : d.vertex p) (hq : d.vertex q) : Walk (Cut d) p q := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((s.complete p).mpr hp)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ((s.complete q).mpr hq)
  have t := connected hx hy
  clear hx hy hp hq
  induction t with
  | stay => exact .stay _
  | step e _ ih => exact .step ((s.cut_iff e.1.1 e.1.2.1).mpr e) ih

theorem forest : Pattern.Forest (s.points.map real) (Cut d) := by
  intro P existsP
  obtain ⟨v,hv,w⟩ := existsP
  rw [points,List.map_map] at hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  obtain ⟨t,ht,pt,uniq⟩ := Pattern.acyclic n s.positive (fun z => P (s.atVertex z)) ⟨x,hx,w⟩
  refine ⟨s.atVertex t,?_,pt,?_⟩
  · rw [points,List.map_map]; exact List.mem_map.mpr ⟨t,ht,rfl⟩
  intro y z py pz ey ez
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((s.complete y).mpr ey.2.1)
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((s.complete z).mpr ez.2.1)
  exact congrArg s.atVertex (uniq _ _ py pz ((s.cut_iff ht hi).mp ey) ((s.cut_iff ht hj).mp ez))

theorem distinct_incident {x : Triple n} (hx : x ∈ vertices n) (pos : 0 < n) :
    (incident x).Nodup := by
  have sub (u v w : Face n) : List.Sublist ((touches u v w).map some) [u] := by
    cases u
    · exact List.nil_sublist _
    · simp only [touches]
      split
      · exact List.Sublist.refl _
      · exact List.nil_sublist _
  have h : List.Sublist ((incident x).map some) (corners x) := by
    simp only [incident,List.map_append]
    exact ((sub x.1 x.2.1 x.2.2).append (sub x.2.1 x.2.2 x.1)).append (sub x.2.2 x.1 x.2.1)
  exact List.Nodup.of_map some ((Pattern.simple hx pos).sublist h)

def retained (x : Triple n) := (incident x).map idx

theorem retained_iff {x : Triple n} (hx : x ∈ vertices n) (j : Fin (n+16)) :
    j ∈ retained x ↔ d.onFace j.succ (s.atVertex x) ∧
      d.onFace (d.tree.parent j) (s.atVertex x) := by
  have eq : (readIdx j) ∈ incident x ↔ j ∈ retained x := by
    constructor
    · intro h;exact List.mem_map.mpr ⟨_,h,idx_read _⟩
    rintro h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    simpa using hk
  rw [← eq,incident_iff,s.fixed]
  have e : j.succ = number (some (readIdx j)) := by simp [number]
  conv => rhs; lhs; rw [e]
  rw [atVertex,s.faces _ hx]
  exact and_congr_right fun _ => (s.faces x hx _).symm

theorem retained_nodup {x : Triple n} (hx : x ∈ vertices n) (pos : 0 < n) :
    (retained x).Nodup :=
  (distinct_incident hx pos).map (fun _ _ h => idx_eq.mp h)

def degreeTable := (vertices n).map (fun x => (s.atVertex x, 3 - (retained x).length))

theorem six_leaves :
    s.degreeTable.map Prod.fst = s.points.map real ∧
    s.degreeTable.countP (fun p => p.2 == 1) = 6 ∧
    s.degreeTable.countP (fun p => p.2 == 3) = 4 ∧
    s.degreeTable.countP (fun p => p.2 == 2) = 2*n+20 := by
  simp only [degreeTable,List.countP_map,retained,List.length_map,List.map_map]
  refine ⟨by rw [points,List.map_map];rfl,?_⟩
  exact Pattern.six_and_four n s.positive

end Shape
end
end Bloom.Plan

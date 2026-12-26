import BloomSurface
import SampleData

namespace Bloom.Checking.Validation
open Bloom Spatial Geometry Sampling
variable {n : Nat}

def facePlane (a : Scheme n) (f : Fin (n+1)) : Plane :=
  let u := (a.planes f).1
  (u 0,u 1,u 2,0-(a.planes f).2)

def wallX (a : Scheme n) (i : Index a) : Plane := (1,0,0,0-(a.vertices.get i).1)
def wallY (a : Scheme n) (i : Index a) : Plane := (0,1,0,0-(a.vertices.get i).2.1)
def wallZ (a : Scheme n) (i : Index a) : Plane := (0,0,1,0-(a.vertices.get i).2.2)

def walls (a : Scheme n) : List Plane :=
  let vs := List.finRange a.vertices.length
  (List.finRange (n+1)).map (facePlane a) ++
    (vs.map (wallX a) ++ (vs.map (wallY a) ++ vs.map (wallZ a)))

structure Zone (a : Scheme n) (p q : V) : Prop where
  zero : ∀ f, gap a f p = 0 ↔ gap a f q = 0
  pos : ∀ f, 0 < gap a f p ↔ 0 < gap a f q
  ge : ∀ k i, coord k (atV a i) ≤ coord k p ↔ coord k (atV a i) ≤ coord k q
  le : ∀ k i, coord k p ≤ coord k (atV a i) ↔ coord k q ≤ coord k (atV a i)

variable {a : Scheme n} {p q : V}

private theorem row (f : Fin (n+1)) (t : V) :
    val (facePlane a f) t = -gap a f t := by
  simp [val,facePlane,gap,toV,dot]
  ring

private theorem axis (k : Fin 3) (i : Index a) :
    ∃ h ∈ walls a, ∀ t : V, val h t = coord k t - coord k (atV a i) := by
  have eq : atV a i = Target.real (a.vertices.get i) := by simp [atV,vertexAt,List.getD]
  have mem (w : Index a → Plane) : w i ∈ (List.finRange a.vertices.length).map w :=
    List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · refine ⟨_,List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (mem (wallX a))))),?_⟩
    intro t
    simp [val,wallX,coord,eq,Target.real,sub_eq_add_neg]
  · refine ⟨_,List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (List.mem_append.mpr (.inl (mem (wallY a))))))),?_⟩
    intro t
    simp [val,wallY,coord,eq,Target.real,sub_eq_add_neg]
  · refine ⟨_,List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (List.mem_append.mpr (.inr (mem (wallZ a))))))),?_⟩
    intro t
    simp [val,wallZ,coord,eq,Target.real,sub_eq_add_neg]

theorem from_signs (signs : ∀ h ∈ walls a,
    (val h p = 0 ↔ val h q = 0) ∧ (val h p < 0 ↔ val h q < 0)) : Zone a p q := by
  have faces (f : Fin (n+1)) :
      (gap a f p = 0 ↔ gap a f q = 0) ∧ (0 < gap a f p ↔ 0 < gap a f q) := by
    have mem : facePlane a f ∈ walls a :=
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨f,List.mem_finRange _,rfl⟩))
    simpa only [row,neg_eq_zero,neg_neg_iff_pos] using signs _ mem
  have axes (k : Fin 3) (i : Index a) :
      (coord k p = coord k (atV a i) ↔ coord k q = coord k (atV a i)) ∧
      (coord k p < coord k (atV a i) ↔ coord k q < coord k (atV a i)) := by
    obtain ⟨h,mem,eq⟩ := axis k i
    simpa only [eq,sub_eq_zero,sub_neg] using signs h mem
  refine ⟨fun f => (faces f).1,fun f => (faces f).2,?_,?_⟩
  · intro k i
    rw [← not_lt,← not_lt,(axes k i).2]
  · intro k i
    simp only [le_iff_lt_or_eq,(axes k i).1,(axes k i).2]

namespace Zone
variable (h : Zone a p q)
include h

theorem volume : (∀ f, 0 < gap a f p) ↔ ∀ f, 0 < gap a f q :=
  forall_congr' h.pos

theorem facets (f : Fin (n+1)) :
    (gap a f p = 0 ∧ ∀ g, g ≠ f → 0 < gap a g p) ↔
    (gap a f q = 0 ∧ ∀ g, g ≠ f → 0 < gap a g q) := by
  simp only [h.zero,h.pos]

theorem feasible : inside a p ↔ inside a q := by
  unfold inside
  apply forall_congr'
  intro f
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq,h.pos,eq_comm (a:=0),eq_comm (a:=0),h.zero]

private theorem same_coord (k : Fin 3) (i : Index a) :
    coord k (atV a i) = coord k p ↔ coord k (atV a i) = coord k q := by
  rw [le_antisymm_iff,le_antisymm_iff,h.ge,h.le]

theorem extreme (i : Index a) :
    (inside a p → keeps a (atV a i) p → atV a i = p) ↔
    (inside a q → keeps a (atV a i) q → atV a i = q) := by
  have test (x : V) : atV a i = x ↔ ∀ k, coord k (atV a i) = coord k x :=
    ⟨by rintro rfl _; rfl,fun b => Prod.ext (b 0) (Prod.ext (b 1) (b 2))⟩
  have eq := (test p).trans ((forall_congr' (fun k => h.same_coord k i)).trans (test q).symm)
  simp only [h.feasible,keeps,h.zero,eq]

theorem high :
    (inside a p → ∀ k, ∃ i, keeps a p (atV a i) ∧ coord k p ≤ coord k (atV a i)) ↔
    (inside a q → ∀ k, ∃ i, keeps a q (atV a i) ∧ coord k q ≤ coord k (atV a i)) := by
  simp only [h.feasible,keeps,h.zero,h.le]

theorem low :
    (inside a p → ∀ k, ∃ i, keeps a p (atV a i) ∧ coord k (atV a i) ≤ coord k p) ↔
    (inside a q → ∀ k, ∃ i, keeps a q (atV a i) ∧ coord k (atV a i) ≤ coord k q) := by
  simp only [h.feasible,keeps,h.zero,h.ge]

end Zone
end Bloom.Checking.Validation

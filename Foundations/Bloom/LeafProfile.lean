import Bloom.PatternForest
import Mathlib.Data.List.Nodup
import Mathlib.Basic.ExistsUnique

namespace Bloom.Pattern
namespace CutLeaves
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {k : Nat}

theorem mem (x : Node k) : atVertex x ∈ vertices (k+1) := by
  rcases x with i|⟨s,i⟩
  · exact core_mem ..
  cases s
  · exact cp_mem (i.val+1) i.isLt
  exact wp_mem (i.val+1) i.isLt

theorem injective : Function.Injective (atVertex (k:=k)) := by
  have disjoint (i : Fin 30) (s : Bool) (j : Fin (k+1)) :
      core (k+1) i ≠ strip s j := by
    have h := List.nodup_append.mp (vertices_nodup (k+1) (by omega))
    have q : core (k+1) i ∈ fixed (k+1) := List.getElem_mem i.isLt
    cases s
    · exact (List.nodup_append.mp h.1).2.2 _ q _
        (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    exact h.2.2 _ (List.mem_append_left _ q) _
      (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  rintro (i|⟨s,i⟩) (j|⟨t,j⟩) e
  · exact congrArg Node.base (Fin.ext ((fixed_nodup k).getElem_inj_iff.mp e))
  · exact (disjoint i t j e).elim
  · exact (disjoint j s i e.symm).elim
  · simp only [atVertex,strip,Prod.mk.injEq,side_eq,panel,Option.some.injEq,Sum.inr.injEq] at e
    rw [e.1,e.2.2]

private abbrev root : Node k := .base 4

private def Step (x y : Node k) := CutEdge (atVertex x) (atVertex y) ∧ Up x y

private theorem descend (x : Node k) : Walk Step x root := by
  have w := real_walk (mem x)
  have lift {u v : Triple (k+1)} (p : Walk CutEdge u v) :
      v = atVertex root → ∀ x, atVertex x = u → Walk Step x root := by
    induction p with
    | stay v =>
      intro e z hz
      rw [injective (hz.trans e)]
      exact .stay _
    | @step u v z e _ ih =>
      intro a i hi
      obtain ⟨j,rfl⟩ := covers e.1.2.1
      subst u
      have rest := ih a j rfl
      rcases orientation e with b|b
      · exact .step ⟨e,b⟩ rest
      cases rest with
      | stay => exact (Nat.not_lt_zero _ b.2).elim
      | step c tail =>
        rw [← b.1,c.2.1]
        exact tail
  exact lift w rfl x rfl

private theorem parent_edge {x : Node k} (ne : x ≠ root) : Step x (inward x) := by
  have p := descend x
  cases p with
  | stay => exact (ne rfl).elim
  | step e _ => rw [e.2.1]; exact e

def tips (k : Nat) : List (Node k) :=
  [.base 2,.base 5,.base 9,.base 12,.base 26,.row true (Fin.last k)]

private theorem tips_iff (x : Node k) : x ∈ tips k ↔ ∀ y, inward y ≠ x := by
  rcases x with i|⟨s,i⟩
  · have a : ∀ i : Fin 30, i ∈ [2,5,9,12,26] ↔
        i ≠ 28 ∧ i ≠ 29 ∧ ∀ j, j ≠ 26 → dad j ≠ i := by decide
    have e : Node.base (k:=k) i ∈ tips k ↔ i ∈ [2,5,9,12,26] := by simp [tips]
    rw [e,a]
    constructor
    · rintro ⟨h,g,f⟩ (j|⟨t,j⟩)
      · rw [inward]
        split
        · simp
        · exact fun b => f j (by assumption) (Node.base.inj b)
      cases t
      · rw [inward]
        split
        · simp
        · exact fun b => g (Node.base.inj b).symm
      rw [inward]
      split
      · exact fun b => h (Node.base.inj b).symm
      · simp
    intro h
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact h (.row true 0) rfl
    · rintro rfl
      exact h (.row false (Fin.last k)) (by simp [inward])
    intro j n e
    exact h (.base j) (by simp [inward,n,e])
  cases s
  · have e : ∃ y, inward y = Node.row false i := by
      by_cases h : i.val = 0
      · refine ⟨.base 26,?_⟩
        rw [show i = 0 from Fin.ext h]
        rfl
      refine ⟨.row false ⟨i.val-1,by omega⟩,?_⟩
      rw [inward,dite_eq_left (by dsimp;omega)]
      congr 1; exact Fin.ext (by dsimp;omega)
    obtain ⟨y,e⟩ := e
    exact ⟨by simp [tips],fun h => (h y e).elim⟩
  simp only [tips,List.mem_cons,Node.row.injEq,List.not_mem_nil,
    reduceCtorEq,false_or,or_false,true_and]
  constructor
  · rintro rfl (j|⟨t,j⟩)
    · rw [inward];split <;> simp
    cases t
    · rw [inward];split <;> simp
    rw [inward]
    split
    · simp
    · simp [Fin.ext_iff];omega
  intro h
  by_contra ne
  have g : i.val < k := by
    have b : i.val ≠ k := fun f => ne (Fin.ext f)
    omega
  apply h (.row true ⟨i.val+1,Nat.succ_lt_succ g⟩)
  simp [inward]

private theorem leaf (x : Node k) :
    (∃! y, CutEdge (atVertex x) y) ↔ x ∈ tips k := by
  rw [tips_iff]
  constructor
  · rintro ⟨q,h,t⟩
    have nr : x ≠ root := by
      rintro rfl
      have a := t _ (cut_symm (parent_edge (x:=Node.base 0) (by simp [root])).1)
      have b := t _ (cut_symm (parent_edge (x:=Node.base 22) (by simp [root])).1)
      exact (by decide : (0:Fin 30) ≠ 22) (Node.base.inj (injective (a.trans b.symm)))
    intro y e
    have g : y ≠ root := by rintro rfl; exact nr e.symm
    have a := parent_edge g
    rw [e] at a
    have b := parent_edge nr
    have q' : inward x = y := injective ((t _ b.1).trans (t _ (cut_symm a.1)).symm)
    have p := b.2.2
    rw [q'] at p
    exact Nat.lt_asymm p a.2.2
  intro h
  have nr : x ≠ root := by rintro rfl;exact h root rfl
  refine ⟨_,(parent_edge nr).1,?_⟩
  intro y e
  obtain ⟨z,rfl⟩ := covers e.1.2.1
  exact congrArg atVertex ((orientation e).resolve_right (fun v => h z v.1)).1.symm

theorem six (n : Nat) (pos : 0 < n) :
    ∃ xs : List (Triple n), xs.Nodup ∧ xs.length = 6 ∧
      ∀ x, x ∈ xs ↔ x ∈ vertices n ∧ ∃! y, CutEdge x y := by
  cases n with
  | zero => contradiction
  | succ k =>
    refine ⟨(tips k).map atVertex, List.Nodup.map injective (by simp [tips]),rfl,?_⟩
    intro x
    constructor
    · intro h
      obtain ⟨y,p,rfl⟩ := List.mem_map.mp h
      exact ⟨mem y,(leaf y).mpr p⟩
    rintro ⟨h,e⟩
    obtain ⟨y,rfl⟩ := covers h
    exact List.mem_map.mpr ⟨y,(leaf y).mp e,rfl⟩

end CutLeaves

variable {n : Nat}

theorem number_injective : Function.Injective (number (n:=n)) :=
  fun _ _ e => by simpa only [face_number] using congrArg face e

def threeBranches {m : Nat} (t : Tree m) : Prop :=
  ∃ bs : List (Fin (m+1)), bs.Nodup ∧ bs.length = 3 ∧
    ∀ f, ∃ cs : List (Fin m), cs.Nodup ∧ (∀ i, i ∈ cs ↔ t.parent i = f) ∧
      (f ∈ bs ↔ 3 ≤ cs.length + if f = 0 then 0 else 1)

theorem three_branches (n : Nat) : threeBranches (tree n) := by
  let bs : List (Face n) := [H,label .B,label .C]
  refine ⟨bs.map number, List.Nodup.map number_injective (by simp [bs,H,label]),rfl,?_⟩
  intro f
  let g := face (n:=n) f
  refine ⟨(children g).map idx,List.Nodup.map (fun _ _ e => idx_eq.mp e) (children_nodup _),?_,?_⟩
  · intro i
    constructor
    · intro h
      obtain ⟨j,a,rfl⟩ := List.mem_map.mp h
      rw [tree_parent,(child_iff _ _).mp a]
      exact number_face _
    intro e
    refine List.mem_map.mpr ⟨readIdx i,(child_iff _ _).mpr ?_,idx_read i⟩
    change number (parent (readIdx i)) = f at e
    exact (face_number _).symm.trans (congrArg face e)
  have mem : f ∈ bs.map number ↔ g ∈ bs := by
    constructor
    · intro h
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp h
      simpa [g]
    exact fun h => List.mem_map.mpr ⟨g,h,number_face _⟩
  have eq : g = H ↔ f = 0 := by
    constructor
    · intro e
      exact (number_face f).symm.trans (congrArg number e)
    · rintro rfl
      rfl
  rw [mem,List.length_map]
  simpa [bs,degree,eq] using (branches g).symm

end Bloom.Pattern

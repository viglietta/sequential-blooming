import Blooming.SignedLocal

namespace Bloom.SignedLocal
open SingleCut SingleCut.Marked
variable {ι : Type}

def agreement (x y r h : Bool) := x.toNat + y.toNat + r.toNat + 2*h.toNat

theorem agreement_exact (x y r h : Bool) :
    agreement x y r h = 3 ↔ r = (x == y) ∧ h = !(x && y) := by
  cases x <;> cases y <;> cases r <;> cases h <;> decide

theorem agreement_bound (x y r h : Bool) :
    agreement x y r h ≤ 5 ∧ agreement x y r h < 16 := by
  have := x.toNat_le
  have := y.toNat_le
  have := r.toNat_le
  have := h.toNat_le
  unfold agreement
  omega

def diffs (x y : ι → Bool) (is : List ι) := is.filter fun i => x i != y i
def high (is : List ι) (r : ι → Bool) (f : Bool) :=
  (is.map fun i => (r i).toNat).sum + f.toNat
def Close (is : List ι) (x y : ι → Bool) : Prop :=
  ∃ (r h : ι → Bool) (f : Bool),
    (∀ i ∈ is, agreement (x i) (y i) (r i) (h i) = 3) ∧ high is r f = is.length

theorem high_sum (is : List ι) (x y r h : ι → Bool)
    (a : ∀ i ∈ is, agreement (x i) (y i) (r i) (h i) = 3) :
    (is.map fun i => (r i).toNat).sum + (diffs x y is).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have q := ((agreement_exact ..).mp (a i List.mem_cons_self)).1
    have k := ih (fun j e => a j (List.mem_cons_of_mem _ e))
    rw [List.map_cons,List.sum_cons,q,List.length_cons,diffs,List.filter_cons]
    unfold diffs at k
    cases x i <;> cases y i <;> simp <;> omega

theorem hamming (is : List ι) (x y : ι → Bool) :
    Close is x y ↔ (diffs x y is).length ≤ 1 := by
  constructor
  · rintro ⟨r,h,f,u,v⟩
    have := high_sum is x y r h u
    have := f.toNat_le
    unfold high at v
    omega
  intro d
  let r i := x i == y i
  let h i := !(x i && y i)
  have a (i) (_ : i ∈ is) : agreement (x i) (y i) (r i) (h i) = 3 :=
    (agreement_exact ..).mpr ⟨rfl,rfl⟩
  refine ⟨r,h,decide ((diffs x y is).length = 1),a,?_⟩
  have := high_sum is x y r h a
  by_cases e : (diffs x y is).length = 1 <;> simp [high,e] <;> omega

theorem diff_mem {x y : ι → Bool} {is : List ι} {i : ι} :
    i ∈ diffs x y is ↔ i ∈ is ∧ x i ≠ y i := by simp [diffs]

theorem close_iff (is : List ι) (every : ∀ i, i ∈ is) (nd : is.Nodup)
    (x y : ι → Bool) :
    Close is x y ↔ x = y ∨ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  rw [hamming]
  constructor
  · intro le
    cases e : diffs x y is with
    | nil =>
      left
      funext i
      apply Classical.byContradiction
      intro n
      have := diff_mem.mpr ⟨every i,n⟩
      rw [e] at this
      contradiction
    | cons i l =>
      have same : l = [] := List.eq_nil_of_length_eq_zero (by rw [e,List.length_cons] at le; omega)
      subst l
      right
      refine ⟨i,(diff_mem.mp (e.symm ▸ List.mem_cons_self : i ∈ diffs x y is)).2,?_⟩
      intro j ne
      apply Classical.byContradiction
      intro n
      have := diff_mem.mpr ⟨every j,n⟩
      simp [e,ne] at this
  rintro (rfl|⟨i,_,only⟩)
  · have empty : diffs x x is = [] := by
      rw [diffs,List.filter_eq_nil_iff]
      simp
    simp [empty]
  have u (j) (h : j ∈ diffs x y is) : j = i := by
    apply Classical.byContradiction
    intro ne
    exact (diff_mem.mp h).2 (only j ne)
  have d : (diffs x y is).Nodup := nd.filter _
  generalize diffs x y is = l at *
  cases l with
  | nil => simp
  | cons z zs =>
    rw [List.nodup_cons] at d
    have nil : zs = [] := by
      cases zs with
      | nil => rfl
      | cons a as =>
        have eq := (u z List.mem_cons_self).trans
          (u a (List.mem_cons_of_mem _ List.mem_cons_self)).symm
        exact (d.1 (List.mem_cons.mpr (.inl eq))).elim
    simp [nil]

theorem reset_or_flip (G : List (Node ι)) (is : List ι) (every : ∀ i, i ∈ is) (nd : is.Nodup)
    (x y : ι → Bool) (q : Bool) :
    ((∃ s : Fin G.length → Slack, ∀ j, row (ports x) q (G.get j) (s j) = target (G.get j)) ∧
     (∃ s : Fin G.length → Slack, ∀ j, row (ports y) q (G.get j) (s j) = target (G.get j)) ∧
     Close is x y) ↔
    ((q = true ∨ valid G x) ∧ x = y) ∨
      Flip (fun z => q = true ∨ valid G z) x y := by
  rw [graph,graph,close_iff is every nd,Flip]
  constructor
  · rintro ⟨a,b,e|e⟩
    · exact .inl ⟨a,e⟩
    exact .inr ⟨a,b,e⟩
  rintro (⟨a,rfl⟩|⟨a,b,e⟩)
  · exact ⟨a,a,.inl rfl⟩
  exact ⟨a,b,.inr e⟩

end Bloom.SignedLocal

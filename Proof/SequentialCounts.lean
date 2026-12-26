import OnceTotal
import BloomTotal
import Bloom.LeafProfile

namespace Bloom.Results
open Spatial Dilate
open ConvexUnfolding.SectionI.Reg3 (prodL prodL_pos)
noncomputable section

theorem ambient_configurations (n : Nat) : Fintype.card (Pose n) = 2^n := by
  simp [Pose]

def bitLength (a : Nat) := a.log2 + 1

private theorem product_estimate (xs : List Nat) :
    prodL xs ≤ 2 ^ (xs.map bitLength).sum := by
  induction xs with
  | nil => simp [prodL]
  | cons x xs ih =>
    rw [prodL,List.map_cons,List.sum_cons,pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self) ih

theorem product_bits (xs : List Nat) (ne : xs ≠ []) (pos : ∀ x ∈ xs, 0 < x) :
    bitLength (prodL xs) ≤ (xs.map bitLength).sum := by
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt (prodL_pos _ pos).ne').mpr
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [prodL,List.map_cons,List.sum_cons,pow_add]
    have hp := prodL_pos xs (fun a ha => pos a (List.mem_cons_of_mem _ ha))
    exact (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self hp).trans_le
      (Nat.mul_le_mul_left _ (product_estimate xs))

def denominators (v : List Target.PointQ) :=
  (v.flatMap fun p => [p.1,p.2.1,p.2.2]).map Rat.den

theorem drawing_nonempty {n : Nat} (d : Target.Drawing n) : d.vertices ≠ [] := by
  obtain ⟨x,hx⟩ := d.promise.1.volume
  have h : d.solid.contains x := fun i => (hx i).le
  obtain ⟨q,hq,_⟩ := Checking.Geometry.supporting_vertex d.promise.1 h 0 1
  have mem := (d.exactList q).mpr hq
  intro e
  simp [e] at mem

theorem multiplier_bits {n : Nat} (d : Target.Drawing n) :
    ∃ k : Nat, 0 < k ∧ factor d.vertices = (k : ℚ) ∧
      bitLength k ≤ ((denominators d.vertices).map bitLength).sum := by
  have hp : ∀ a ∈ denominators d.vertices, 0 < a := by
    intro a ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    exact q.den_pos
  have ne : denominators d.vertices ≠ [] := by
    have h := drawing_nonempty d
    cases e : d.vertices with
    | nil => contradiction
    | cons p ps => simp [denominators]
  exact ⟨prodL (denominators d.vertices),prodL_pos _ hp,rfl,product_bits _ ne hp⟩

namespace Chain
open Pattern

variable {n : Nat}

def stretch : Hinge n → Hinge (n+1)
  | .inl s => .inl s
  | .inr i => .inr i.castSucc

def embed : Face n → Face (n+1) := Option.map stretch

theorem stretch_injective : Function.Injective (stretch (n:=n)) := by
  rintro (s|i) (t|j) h <;> simp [stretch] at h ⊢ <;> assumption

theorem embed_injective : Function.Injective (embed (n:=n)) := by
  rintro (_|s) (_|t) h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (stretch_injective (Option.some.inj h))

theorem fresh : ∀ x : Face n, embed x ≠ panel (Fin.last n) := by
  rintro (_|s|i)
  · intro h; cases h
  · intro h; cases h
  · exact fun h => (Fin.castSucc_ne_last i) (Sum.inr.inj (Option.some.inj h))

theorem all_faces (y : Face (n+1)) : y = panel (Fin.last n) ∨ ∃ x : Face n, y = embed x := by
  rcases y with _|s|i
  · exact .inr ⟨none,rfl⟩
  · exact .inr ⟨label s,rfl⟩
  · cases i using Fin.lastCases with
    | last => exact .inl rfl
    | cast i => exact .inr ⟨panel i,rfl⟩

private theorem embed_F (k : Nat) (p : k ≤ n) :
    embed (F k p) = F k (Nat.le_succ_of_le p) := by
  cases k <;> rfl

theorem old_edge (h : Hinge n) (ne : h ≠ .inl .guard) :
    (tree (n+1)).parent (idx (stretch h)) = number (embed (parent h)) := by
  rw [tree_parent]
  apply congrArg number
  cases h with
  | inl s =>
    have hs : s ≠ .guard := fun h => ne (congrArg Sum.inl h)
    simp only [stretch,parent,ite_eq_right hs]
    cases parentFlag s <;> rfl
  | inr i => exact (embed_F i.val i.isLt.le).symm

theorem split_edge (n : Nat) :
    (tree (n+1)).parent (idx (.inl .guard)) = number (panel (Fin.last n)) ∧
    (tree (n+1)).parent (idx (.inr (Fin.last n))) =
      number (embed (parent (n:=n) (.inl .guard))) := by
  rw [tree_parent,tree_parent]
  exact ⟨rfl,congrArg number (embed_F n le_rfl).symm⟩

end Chain
end
end Bloom.Results

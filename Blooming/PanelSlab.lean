import Blooming.PanelRoof

namespace Bloom.Mesh.Frame
open Spatial
noncomputable section
variable {n : Nat} (f : Frame n) {x : V}

theorem rise (k j : Nat) (h : k ≤ j) (l : j ≤ n) (dep : 0 ≤ x.2.1)
    (side : 832 < x.1) :
    (f.roof j).atP x ≤ (f.roof k).atP x + sumTo f.β j * x.2.1 := by
  induction j, h using Nat.le_induction with
  | base =>
    have p : 0 ≤ sumTo f.β k := f.mass_mono (Nat.zero_le k)
    exact le_add_of_nonneg_right (mul_nonneg p dep)
  | succ j h ih =>
    let i : Fin n := ⟨j,l⟩
    have p : 0 ≤ f.D x.1 i := by
      rw [f.line]
      exact mul_nonneg (by linarith only [side,(f.band i).2]) (by linarith only [(f.inc i).1])
    change (f.roof (i.val+1)).atP x ≤ _ + sumTo f.β (i.val+1) * _
    rw [f.step_gap,increment]
    have q : (f.roof i.val).atP x ≤ (f.roof k).atP x + sumTo f.β i.val * x.2.1 :=
      ih (Nat.le_of_succ_le l)
    linarith only [q,mul_nonneg (f.pos i).le p]

theorem slab (k : Nat) (h : k ≤ n) {κ c : ℝ} (p : 0 < κ)
    (tiny : 2 * f.mass ≤ κ/4096) (cap : c ≤ 831 * κ)
    (dep : 0 ≤ x.2.1)
    (guard : (f.roof k).atP x ≤ (f.roof n).atP x + c - κ*x.1) :
    (788 ≤ x.1 ∧ x.1 ≤ 832) ∨ ∀ i, f.D x.1 i < x.2.1 := by
  rcases lt_or_ge x.1 788 with left|left
  · right
    intro i
    rw [f.line]
    exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (by linarith only [left,(f.band i).1])
      (by linarith only [(f.inc i).1])) dep
  rcases le_or_gt x.1 832 with right|right
  · exact .inl ⟨left,right⟩
  right
  intro i
  have bound : f.D x.1 i ≤ x.1 := by
    rw [f.line]
    have low := (f.band i).1
    have hi := (f.band i).2
    exact (mul_le_of_le_one_right (by linarith) (show f.slope i ≤ 1 by
      linarith only [(f.inc i).2])).trans (by linarith)
  apply bound.trans_lt
  by_contra! a
  have q : (f.roof n).atP x ≤ (f.roof k).atP x + f.mass * x.2.1 :=
    f.rise k n h le_rfl dep right
  have d := mul_le_mul_of_nonneg_right tiny dep
  linarith only [q,guard,d,cap,mul_le_mul_of_nonneg_left a p.le,
    mul_lt_mul_of_pos_left right p,p]

end
end Bloom.Mesh.Frame

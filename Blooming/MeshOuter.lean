import Blooming.MeshGuard
namespace Bloom.Mesh.Frame
noncomputable section
variable {n : Nat} (f : Frame n) {r d a κ : ℝ}

theorem front (l : r ≤ 788) (p : 0 ≤ d) : f.Unique 0 r d := by
  intro j h m
  have inc (i : Fin n) : f.height i.val r d < f.height (i.val+1) r d := by
    rw [f.step,f.line]
    have v := mul_neg_of_neg_of_pos (sub_neg.mpr (l.trans_lt (f.band i).1))
      (show 0 < f.slope i by linarith only [(f.inc i).1])
    exact lt_add_of_pos_right _ (mul_pos (f.pos i) (sub_pos.mpr (v.trans_le p)))
  induction j with
  | zero => exact False.elim (m rfl)
  | succ j ih =>
    have e := inc ⟨j,h⟩
    by_cases z : j = 0
    · subst j; exact e
    · exact (ih (by omega) z).trans e

namespace Small
variable {f : Frame n} (s : f.Small a κ)
include s

theorem before (l : r ≤ 788) (p : 0 ≤ d) :
    f.Unique 0 r d ∧ f.height 0 r d < f.guard κ r d := by
  have e := f.front l p
  have h : f.height 0 r d ≤ f.height n r d := by
    by_cases b : n = 0
    · subst n;exact le_rfl
    · exact (e n le_rfl b).le
  exact ⟨e,h.trans_lt (lt_sub_iff_add_lt.mpr
    (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg s.pos (by linarith))))⟩

theorem beyond (l : 832 ≤ r) (u : r ≤ 4000) (p : |d| ≤ 3000) :
    ∀ j ≤ n, f.guard κ r d < f.height j r d := by
  have t (i : Fin n) : |d-f.D r i| ≤ 3600 := by
    rw [f.line,abs_le]
    have y := f.inc i
    have b : 0 < f.slope i := by linarith only [y.1]
    have g : 0 ≤ r-f.start i := by linarith only [l,(f.band i).2]
    have e := mul_le_mul_of_nonneg_right
      (show r-f.start i ≤ 3300 by linarith only [u,(f.band i).1]) b.le
    constructor <;> linarith only [abs_le.mp p,e,y.2,mul_nonneg g b.le]
  intro j v
  have m := mul_le_mul_of_nonneg_left l s.pos.le
  unfold guard
  linarith only [s.budget,s.pos,m,(abs_le.mp (f.height_bound v (by norm_num) t)).1,
    (abs_le.mp (f.height_bound le_rfl (by norm_num) t)).2]

theorem terminal (l : 832 ≤ r) (u : r ≤ 833) (p : 7 ≤ d) (q : d ≤ 8) :
    0 < d+a*f.guard κ r d ∧ ∀ j ≤ n, f.guard κ r d < f.height j r d := by
  have t (i : Fin n) : |d-f.D r i| ≤ 10 := by
    rw [f.line,abs_le]
    have y := f.inc i
    have b : 0 < f.slope i := by linarith only [y.1]
    have g : 0 ≤ r-f.start i := by linarith only [l,(f.band i).2]
    have e := mul_le_mul_of_nonneg_right
      (show r-f.start i ≤ 45 by linarith only [u,(f.band i).1]) b.le
    constructor <;> linarith only [p,q,e,y.2,mul_nonneg g b.le]
  have b : -(31/10) < f.guard κ r d := by
    unfold guard
    linarith only [s.one,s.budget,mul_le_mul_of_nonneg_left u s.pos.le,
      (abs_le.mp (f.height_bound le_rfl (by norm_num) t)).1]
  exact ⟨by linarith only [p,s.upper,mul_lt_mul_of_pos_left b s.side],
    s.beyond l (by linarith) (by rw [abs_le];constructor <;> linarith)⟩

end Small
end
end Bloom.Mesh.Frame

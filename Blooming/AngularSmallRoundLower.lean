import Blooming.AngularSmallRoundBounds
namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Compact.Emit Angular.Fan Angular.Fan.Round
noncomputable section

variable {d : Setup} {h : ℚ}

theorem fill_lower (c : ℚ) (v : Fixed) (d : Setup)
    {x : ℚ} (z : 46/100 ≤ (x:ℝ) ∧ (x:ℝ) ≤ 51/100) :
    7/10 ≤ ((build c v (fill d x)).cot:ℝ) := by
  change 7/10 ≤ (cot x:ℝ)
  have a := between (by norm_num) (by norm_num) z z
  unfold cot
  push_cast
  rw [← div_eq_mul_inv,le_div_iff₀ (show 0 < 2 * (x:ℝ) by linarith only [z])]
  linarith only [a,z]

theorem align_cot (c : ℚ) (v : Fixed) (e : Near d.u) (a : Angle h) :
    7/10 ≤ ((build c v (align c v d h)).cot:ℝ) :=
  fill_lower c v d (half_bounds (strong (b:=raw c v d) (p:=digits c v)
    (by unfold digits demand;omega) e) a)

end
end Bloom.Plan.EmitPlane.Instrument

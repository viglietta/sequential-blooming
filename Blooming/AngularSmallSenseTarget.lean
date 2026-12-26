import Blooming.AngularSmallSenseMiddle
import Blooming.AngularSmallSenseRates
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ}

theorem selector_index (v : Fixed) :
    (Compact.selector v.G v.a v.b).val = 2*(v.m+2) := selector_rank (register v)

theorem base_low (c : ℚ) (v : Fixed) :
    -(lowCap c v:ℝ) =
      Scale.eps (step c v) * (left₀ (register v) - (Lm (register v):ℝ)/8) := by
  unfold lowCap Scale.eps left₀ Lm
  rw [selector_index]
  push_cast
  ring

theorem base_mid (c : ℚ) (v : Fixed) :
    -(highCap c v:ℝ) = Scale.eps (step c v) * middle₀ (register v) := by
  unfold highCap Scale.eps middle₀ rank spacing
  rw [selector_index,selector_rank]
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem base_top (v : Fixed) :
    (Forge.du v:ℝ) = top₀ (register v) - Reading.exitMark (register v) ∧
    (Forge.dl v:ℝ) = top₀ (register v) - Reading.stopMark (register v) := by
  rw [Reading.stopping,Reading.leaving]
  unfold Forge.du Forge.dl Forge.upper top₀
  rw [selector_index]
  push_cast
  constructor <;> ring

theorem base_tip (pos : 0 < c) (v : Fixed) :
    let r := rates pos v
    (Forge.gStar c v:ℝ) = r.kd * (r.ε * (top₀ (register v)-Reading.exitMark (register v))) ∧
    r.c₀ * (Forge.qStar c v:ℝ) =
      (r.ks-r.kd)*(r.ε * (top₀ (register v)-Reading.exitMark (register v))) -
        r.ks*Reading.span (register v) r := by
  let r := rates pos v
  have z : r.c₀ ≠ 0 := by linarith only [r.c_lo]
  simp only [Forge.gStar,Forge.qStar,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,
    (base_top v).1,(base_top v).2,Reading.span]
  change r.ε * r.kd * _ = _ ∧ r.c₀ * (r.ε * (r.ks * _ - r.kd * _) / r.c₀) = _
  rw [mul_div_cancel₀ _ z]
  constructor <;> ring

theorem gap (t : Test m A) : Scale.leftDrop t = (M t:ℝ) + K t + 1/4 := by
  unfold Scale.leftDrop Le Lm
  push_cast
  ring

theorem gap_step (v : Fixed) : (Forge.gap v:ℝ) = Scale.leftDrop (register v) := by
  rw [gap,Forge.gap]
  push_cast
  rfl

end
end Bloom.Angular.Sense

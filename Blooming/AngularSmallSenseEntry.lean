import Blooming.AngularSmallSenseDrop
import Blooming.AngularSmallSenseTarget
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}

theorem speed_error (h : Fine c L) (v : Fixed) :
    |(Forge.velocity c v:ℝ) - Real.sqrt
      (2 * acceleration c v * eps (τ c v) * leftDrop (register v))| ≤
        L * (cap v * eps (τ c v)) := by
  have t := h.tiny v
  have a : 0 ≤ acceleration c v := by linarith only [(accel_fit c v).1]
  have u := (drop_range (register v)).1
  have p : 0 < eps (τ c v) := pow_pos t.pos 4
  let q := 2 * Reference.measured Forge.accel_ok (digits c v) * step c v ^ 4 * Forge.gap v
  have e : (q:ℝ) = 2 * acceleration c v * eps (τ c v) * leftDrop (register v) := by
    unfold q
    push_cast
    rw [gap_step]
    rfl
  have nq : 0 ≤ (q:ℝ) := by rw [e];positivity
  obtain ⟨_,l,g⟩ := root_error _ (digits c v) nq
  rw [e] at l g
  have j : eps (τ c v) ≤ L * (cap v * eps (τ c v)) :=
    (le_mul_of_one_le_left p.le t.big).trans
      (le_mul_of_one_le_left (mul_nonneg t.budget.le p.le) h.large)
  have z : (step c v:ℝ)^6 ≤ eps (τ c v) :=
    pow_le_pow_of_le_one t.pos.le (t.tiny.trans t.unit) (by decide : 4 ≤ 6)
  change |(ConvexUnfolding.SectionC.SourceRounding.floorSqrt q (digits c v):ℝ) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith only [l,g,digits_bound h.pos v,j,z,p]

theorem entry_drop (h : Fine c L) (v : Fixed) {a b : ℝ}
    (ha : |a - acceleration c v| ≤ L * nu (cap v) (τ c v))
    (hb : |b - Forge.velocity c v| ≤ L * (cap v * eps (τ c v))) :
    |drop a b - eps (τ c v) * leftDrop (register v)| ≤ 128 * fault c v L := by
  let a₀ := acceleration c v
  let w := Real.sqrt (2 * a₀ * eps (τ c v) * leftDrop (register v))
  have lo : 1 ≤ a := by linarith only [abs_le.mp ha,h.capped v,(accel_fit c v).1]
  have dw : |b-w| ≤ 2 * (L * (cap v * eps (τ c v))) := by
    have ew := speed_error h v
    unfold w a₀
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hb,abs_le.mp ew]
  have pw : 0 ≤ w := Real.sqrt_nonneg _
  have t := h.tiny v
  have pp : 0 < eps (τ c v) := pow_pos t.pos 4
  apply drop_close h.large lo ha dw _ _ _ _ (h.product v)
  · rw [abs_of_nonneg pw]
    exact tangent_target _ _ _ (accel_fit c v).2
  · unfold w
    rw [target_square _ _ _ (by unfold a₀;linarith only [(accel_fit c v).1])]
    ring
  · rw [abs_of_pos (mul_pos pp (drop_range _).1),mul_comm]
    exact mul_le_mul_of_nonneg_right (drop_range _).2 pp.le
  have be : L * (τ c v)^2 ≤ 1 := (h.linear v).trans (by norm_num)
  have m := mul_le_mul_of_nonneg_right be (mul_nonneg t.budget.le (sq_nonneg (τ c v)))
  unfold nu eps
  linarith only [m]

end
end Bloom.Angular.Sense

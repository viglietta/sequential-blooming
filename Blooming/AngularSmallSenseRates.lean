import Blooming.AngularSmallSenseSum
import Blooming.EmitPlaneIntervals
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ}
abbrev Bits (v : Fixed) := State (v.m + 2) (Compact.Aux v.m v.G.length)

open Plan.EmitPlane.Instrument.Forge Plan.EmitPlane.Reference

theorem small_error {f : Cert.Ref.X} (ok : Valid f) {a b : ℝ}
    (h : a ≤ Cert.Expr.eval Cert.realRoot truth f ∧ Cert.Expr.eval Cert.realRoot truth f ≤ b)
    (c : ℚ) (v : Fixed) :
    a - 1/100000 ≤ (measured ok (digits c v):ℝ) ∧
      (measured ok (digits c v):ℝ) ≤ b + 1/100000 := by
  have z := abs_le.mp (measured_error ok (digits c v))
  have g := Fan.Round.grid (show 60 ≤ digits c v by unfold digits demand;omega)
  constructor <;> linarith only [z,g,h]

def rates (pos : 0 < c) (v : Fixed) : Reading.Rates where
  ε := Scale.eps (step c v)
  kd := measured kD_ok (digits c v)
  ks := measured kS_ok (digits c v)
  c₀ := measured cZero_ok (digits c v)
  positive := by
    have h : 0 < (MachineGraph.scaleBudget (register v):ℚ) := by
      exact_mod_cast (show 0 < MachineGraph.scaleBudget (register v) from Scale.terminal_budget _)
    unfold Scale.eps
    have : 0 < step c v := by unfold step;positivity
    positivity
  kd_lo := by linarith only [small_error kD_ok (kD_bounds at_root.1) c v]
  kd_hi := by linarith only [small_error kD_ok (kD_bounds at_root.1) c v]
  ks_lo := by linarith only [small_error kS_ok (kS_bounds at_root.1) c v]
  ks_hi := by linarith only [small_error kS_ok (kS_bounds at_root.1) c v]
  c_lo := by linarith only [small_error cZero_ok (cZero_bounds at_root.1) c v]
  c_hi := by linarith only [small_error cZero_ok (cZero_bounds at_root.1) c v]

def acceleration (c : ℚ) (v : Fixed) : ℝ := measured accel_ok (digits c v)

theorem accel_fit (c : ℚ) (v : Fixed) :
    277 ≤ acceleration c v ∧ acceleration c v ≤ 278 := by
  unfold acceleration
  constructor <;> linarith only [small_error accel_ok (accel_bounds at_root.1) c v]

end
end Bloom.Angular.Sense

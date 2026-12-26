import Blooming.EmitPlaneWall

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

open Reference (measured_error at_root)

theorem approximation (c : ℚ) (v : Fixed) {f : X} (h : Reference.Valid f) :
    |(Reference.measured h (digits c v):ℝ) - Cert.Expr.eval Cert.realRoot Reference.truth f| ≤
      1/10000 := by
  have t : 80 ≤ digits c v := by unfold digits demand;omega
  have w : (2:ℝ)^80 ≤ 2^(digits c v) := pow_le_pow_right₀ (by norm_num) t
  refine (measured_error h _).trans ?_
  rw [Scale.dyadic,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [w]

theorem rounding (c : ℚ) (v : Fixed) :
    1 ≤ (Reference.measured cZero_ok (digits c v):ℝ) ∧
    |(Reference.measured kD_ok (digits c v):ℝ)| ≤ 1 ∧
    |(Reference.measured kS_ok (digits c v):ℝ)| ≤ 3 ∧
    0 < (Reference.measured accel_ok (digits c v):ℝ) ∧
    (Reference.measured accel_ok (digits c v):ℝ) ≤ 278 := by
  have g := fun {f : X} (h : Reference.Valid f) => abs_le.mp (approximation c v h)
  rw [abs_le,abs_le]
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · linarith only [g cZero_ok,cZero_bounds at_root.1]
  all_goals first
    | linarith only [g kD_ok,kD_bounds at_root.1]
    | linarith only [g kS_ok,kS_bounds at_root.1]
    | linarith only [g accel_ok,accel_bounds at_root.1]

theorem weights_bound (v : Fixed) :
    let B : ℝ := MachineGraph.scaleBudget (register v)
    |(du v:ℝ)| ≤ B ∧ |(dl v:ℝ)| ≤ B ∧ (gap v:ℝ) = Scale.leftDrop (register v) := by
  let d := register v
  let i := Pattern.slotNum d .z
  have m := M_pos v
  have q := Scale.reserve d
  have t : (d.T:ℝ) ≤ Logic.K d := by exact_mod_cast (graph v).bounded
  have x : (i.val:ℝ) ≤ Logic.N d := by exact_mod_cast i.isLt.le
  have w := mul_le_mul_of_nonneg_left x m.le
  have low := mul_nonneg m.le (Nat.cast_nonneg (α:=ℝ) i.val)
  have n := (Scale.ranges d).2.2.1
  have p := Nat.cast_nonneg (α:=ℝ) d.T
  have u := Nat.cast_nonneg (α:=ℝ) (Logic.K d)
  dsimp only [du,dl,upper]
  push_cast
  change |-(11/10) * (Logic.M d:ℝ)*i.val - d.T + 1/8| ≤ _ ∧
    |-(11/10) * (Logic.M d:ℝ)*i.val - d.T - 6/5*Logic.M d - Logic.K d - 1/8| ≤ _ ∧ _
  unfold d at *
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  all_goals try linarith only [m,q,t,w,low,n,p,u]
  unfold gap Scale.leftDrop Logic.Le Logic.Lm
  push_cast
  ring

end
end Bloom.Plan.EmitPlane.Instrument.Forge

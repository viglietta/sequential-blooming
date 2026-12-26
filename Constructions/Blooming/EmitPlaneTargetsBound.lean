import Blooming.EmitPlaneRounding

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

variable {c : ℚ} (pos : 0 < c) (lim : c ≤ 1/4096)
include pos lim

theorem speed (v : Fixed) : 0 ≤ (velocity c v:ℝ) ∧
    (velocity c v:ℝ) ≤ 24 * Scale.nu (MachineGraph.scaleBudget (register v)) (step c v) := by
  have h := Instrument.small pos (lim.trans (by norm_num)) v
  let z := Reference.measured accel_ok (digits c v)
  have a : 0 < (z:ℝ) ∧ (z:ℝ) ≤ 278 := (rounding c v).2.2.2
  have b := (weights_bound v).2.2
  have p : 0 ≤ ((2*z*step c v ^ 4 * gap v:ℚ):ℝ) := by
    push_cast
    rw [b]
    exact (mul_pos (mul_pos (mul_pos (by norm_num) a.1)
      (pow_pos h.pos 4)) (Scale.drop_range _).1).le
  obtain ⟨l,u,_⟩ := root_error _ (digits c v) p
  push_cast at u
  rw [b] at u
  exact ⟨l,u.trans (Scale.tangent_target _ _ _ a.2)⟩

theorem magnitudes (v : Fixed) : |(gStar c v:ℝ)| ≤ step c v ∧
    |(qStar c v:ℝ)| ≤ 4*(step c v:ℝ) := by
  have h := Instrument.small pos (lim.trans (by norm_num)) v
  obtain ⟨r,d,s,_⟩ := rounding c v
  obtain ⟨u,l,_⟩ := weights_bound v
  have a := mul_le_mul d u (abs_nonneg _) zero_le_one
  have b := mul_le_mul s l (abs_nonneg _) (by norm_num)
  have t := pow_nonneg h.pos.le 4
  have e := pay pos lim v
  unfold gStar qStar
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_sub]
  constructor
  · rw [mul_assoc,abs_mul,abs_of_nonneg t,abs_mul]
    exact (mul_le_mul_of_nonneg_left a t).trans (by simpa using e)
  rw [abs_div,abs_mul,abs_of_nonneg t]
  apply (div_le_self (mul_nonneg t (abs_nonneg _)) (r.trans (le_abs_self _))).trans
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) t).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add b a) t,e]

theorem bound (v : Fixed) (i : Correct.Knob) :
    |(command c v i:ℝ)| ≤ 2000*(step c v:ℝ) := by
  have h := Instrument.small pos (lim.trans (by norm_num)) v
  obtain ⟨a,b,d⟩ := wall_bounds pos lim v
  have j := (Blend.cap_step pos lim v).1
  have m := magnitudes pos lim v
  have w := speed pos lim v
  have n : Scale.nu (MachineGraph.scaleBudget (register v)) (step c v) ≤ step c v := by
    unfold Scale.nu
    linarith only [mul_le_mul_of_nonneg_right (h.Bt.trans h.unit) h.pos.le]
  cases i
  · linarith only [a,h.pos]
  · linarith only [b,h.pos]
  · linarith only [d,h.pos]
  all_goals rw [command]
  · linarith only [j,h.pos]
  · linarith only [m,h.pos]
  · linarith only [m,h.pos]
  rw [abs_of_nonneg w.1]
  linarith only [w,n,h.pos]

end
end Bloom.Plan.EmitPlane.Instrument.Forge

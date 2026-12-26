import Blooming.EmitPlaneTerminal
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

def Fit (j : Code) (x : ℝ) := (zone j).Holds (x * (Cert.grid:ℝ))
theorem tiny {p : ℕ} (h : 80 ≤ p) : Scale.dyadic p ≤ 1/10^23 := by
  unfold Scale.dyadic
  have a := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  exact one_div_le_one_div_of_le (by positivity) ((by norm_num : (10:ℝ)^23 ≤ 2^80).trans a)

theorem close {q : ℚ} {p : Nat} {lo hi a b : ℝ}
    (c : 80 ≤ p) (h : lo ≤ (q:ℝ) ∧ (q:ℝ) ≤ hi)
    (pl : 0 < lo) (pb : 0 ≤ b)
    (left : (a + 1/10^23)^2 * hi ≤ 1) (right : 1 ≤ b^2 * lo) :
    a ≤ (invMag q p:ℝ) ∧ (invMag q p:ℝ) ≤ b := by
  have pos := pl.trans_le h.1
  have k := Real.sqrt_pos.mpr pos
  have r := Round.error q p pos.le
  constructor
  · have z : a + 1/10^23 ≤ (Real.sqrt (q:ℝ))⁻¹ := by
      rw [← one_div,le_div_iff₀ k]
      have e : ((a+1/10^23) * Real.sqrt (q:ℝ))^2 ≤ 1 := by
        rw [mul_pow,Real.sq_sqrt pos.le]
        exact (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)).trans left
      nlinarith only [e]
    linarith only [z,tiny c,r.2.2]
  · refine r.2.1.trans ?_
    rw [← one_div,div_le_iff₀ k]
    have e : 1 ≤ (b * Real.sqrt (q:ℝ))^2 := by
      rw [mul_pow,Real.sq_sqrt pos.le]
      exact right.trans (mul_le_mul_of_nonneg_left h.1 (sq_nonneg _))
    nlinarith only [e,mul_nonneg pb k.le]

theorem root_fit {q : ℚ} {p : Nat} {lo hi : ℝ} (j : Code) (c : 80 ≤ p)
    (h : lo ≤ (q:ℝ) ∧ (q:ℝ) ≤ hi) (pl : 0 < lo)
    (pb : 0 ≤ ((zone j).hi:ℝ) / Cert.grid)
    (left : (((zone j).lo:ℝ)/Cert.grid + 1/10^23)^2 * hi ≤ 1)
    (right : 1 ≤ (((zone j).hi:ℝ)/Cert.grid)^2 * lo) :
    Fit j (invMag q p) := by
  obtain ⟨a,b⟩ := close c h pl pb left right
  exact ⟨(div_le_iff₀ scale_pos).mp a,(le_div_iff₀ scale_pos).mp b⟩

variable {x : RPoint} (h : Reference.cast x ∈ region)
include h
theorem u_bound : Fit .u (x .u) := by
  have z := h Param.u
  norm_num [Cert.Box.Holds,Fit,zone,between,bounds,Cert.grid,centerTick,Reference.cast] at z ⊢
  constructor <;> linarith only [z]

theorem core_bound : 7759869835316157/100000 ≤ (base (x .u):ℝ) ∧
    (base (x .u):ℝ) ≤ 7759869835316159/100000 := by
  have z := h Param.u
  norm_num [Cert.Box.Holds,bounds,Cert.grid,centerTick,Reference.cast] at z
  rw [base_real]
  have p := (Reference.range h .u).1
  change (0:ℝ) < x .u at p
  unfold baseSq
  have l := mul_le_mul z.1 z.1 (by norm_num) (by positivity)
  have r := mul_self_le_mul_self (by positivity) z.2
  constructor <;> linarith only [l,r,z]

theorem scales {p : ℕ} (t : 80 ≤ p) :
    Fit .rs (invMag 842805 p) ∧ Fit .ds (invMag (842805 * base (x .u)) p) ∧
    Fit .ss (invMag (base (x .u)) p) ∧ Fit .cs (invMag 19395369 p) := by
  have z := core_bound h
  have j : 65400570965536330 ≤ ((842805 * base (x .u):ℚ):ℝ) ∧
      ((842805 * base (x .u):ℚ):ℝ) ≤ 65400570965536360 := by
    push_cast
    constructor <;> linarith only [z]
  refine ⟨root_fit (lo:=842805) (hi:=842805) _ t ?_ ?_ ?_ ?_ ?_,
    root_fit _ t j ?_ ?_ ?_ ?_,root_fit _ t z ?_ ?_ ?_ ?_,
    root_fit (lo:=19395369) (hi:=19395369) _ t ?_ ?_ ?_ ?_ ?_⟩
  all_goals norm_num [zone,between,Cert.grid]

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

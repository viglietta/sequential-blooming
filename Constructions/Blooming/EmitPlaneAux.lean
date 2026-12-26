import Blooming.EmitPlaneAngles
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

open Cert (Expr realRoot)

theorem axis_bound {p : ℕ} (t : 80 ≤ p) :
    (angles .r).Holds ((Blend.axisMag p:ℝ) * Cert.grid) := by
  have m := root_error 229 p (by norm_num)
  rw [Rat.cast_ofNat] at m
  have z := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 229)
  have k : 15132745950421/10^12 ≤ Real.sqrt 229 ∧
      Real.sqrt 229 ≤ 15132745950422/10^12 := by
    constructor <;> nlinarith only [Real.sqrt_nonneg 229,z]
  norm_num [angles,between,Cert.grid,Cert.Box.Holds,Blend.axisMag]
  constructor <;> linarith only [m,k,tiny t]

theorem data_bound {x : RPoint} (h : Reference.cast x ∈ region)
    {p : ℕ} (t : 80 ≤ p) {q : ℚ} (s : |(q:ℝ)| ≤ 1/10^25) :
    Cert.Brackets angles (aux x p q) := by
  intro j
  obtain ⟨ar,ad,as',ac⟩ := scales h t
  cases j with
  | u => exact u_bound h
  | rs => exact ar
  | ds => exact ad
  | ss => exact as'
  | cs => exact ac
  | r => exact axis_bound t
  | p =>
    have z := h Param.y
    norm_num [angles,aux,between,Cert.grid,Cert.Box.Holds,Reference.cast,bounds,centerTick] at z ⊢
    constructor <;> linarith only [z]
  | taper =>
    have z := h Param.h
    norm_num [angles,aux,between,Cert.grid,Cert.Box.Holds,Reference.cast,bounds,centerTick] at z ⊢
    constructor <;> linarith only [z]
  | eta =>
    norm_num [angles,aux,between,Cert.grid,Cert.Box.Holds]
    constructor <;> linarith only [abs_le.mp s]
  | _ => norm_num [angles,aux,zone,between,Cert.grid,Cert.Box.Holds]

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

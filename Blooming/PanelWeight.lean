import Blooming.PanelRules
import Blooming.AngularSmallSenseTrend
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Realize Target
open Cert.Ref.Panel (pt U)
open Cert.Ref (bounds)
open Pattern
namespace Trend
variable (g : Trend ℱ c X v)

open Blend Angular.Fan.Round
open ConvexUnfolding.SectionC.SourceRounding

abbrev digitsAt (c : α → ℚ) (X : α → Sample) (i : α) := Instrument.digits (c i) (X i).input
abbrev refAt (c : α → ℚ) (X : α → Sample) (i : α) := Trial.base (c i) (X i).input

theorem within (i : α) : Cert.Brackets bounds (refAt c X i) :=
  Forge.agent_ok (c i) (X i).input

include g
theorem weight_left : Accuracy.Near ℱ (precision X)
    (fun i => (parentMag (digitsAt c X i):ℝ)) (fun _ => C₀) C₀ := by
  refine ⟨(weight_limit g.axis_prec).1,tendsto_const_nhds,1,zero_le_one,Eventually.of_forall ?_⟩
  intro i
  have a : (parentMag (digitsAt c X i):ℝ) ≤ C₀ ∧
      C₀ < parentMag (digitsAt c X i) + Scale.dyadic (digitsAt c X i) :=
    by simpa only [parentMag,C₀,Rat.cast_ofNat] using (error 19395369 (digitsAt c X i) (by norm_num)).2
  rw [one_mul,abs_of_nonpos (sub_nonpos.mpr a.1)]
  exact le_trans (by linarith only [a.2] : _ ≤ Scale.dyadic (digitsAt c X i)) (g.axis_eps i)

theorem weight_right : Accuracy.Near ℱ (precision X)
    (fun i => (axisMag (digitsAt c X i):ℝ)) (fun _ => K₀) K₀ := by
  refine ⟨(weight_limit g.axis_prec).2,tendsto_const_nhds,1,zero_le_one,Eventually.of_forall ?_⟩
  intro i
  have a : (axisMag (digitsAt c X i):ℝ) ≤ K₀ ∧
      K₀ < axisMag (digitsAt c X i) + Scale.dyadic (digitsAt c X i) :=
    by simpa only [axisMag,K₀,Rat.cast_ofNat] using (root_error 229 (digitsAt c X i) (by norm_num)).2
  rw [one_mul,abs_of_nonpos (sub_nonpos.mpr a.1)]
  exact le_trans (by linarith only [a.2] : _ ≤ Scale.dyadic (digitsAt c X i)) (g.axis_eps i)

theorem weightR : Accuracy.Near ℱ (precision X)
    (fun i => ((X i).seed.rMix:ℝ)) (fun i => fraction (refAt c X i .y)) (fraction (v .y)) := by
  have y := Accuracy.Near.same (precision X) (g.root .y)
  have a := g.weight_left.mul ((((Accuracy.Near.const _ _ 1).sub (y.mul y)).mul
    ((Accuracy.Near.const _ _ 81).mul g.weight_right)).add ((Accuracy.Near.const _ _ 8460).mul y))
  have m := a.div (a.add ((Accuracy.Near.const _ _ 2).mul y))
    (Blend.positive (Blend.band g.box (t:=v .y) (by norm_num))).ne'
  refine m.change ?_ (fun _ => rfl) rfl
  intro i
  rw [g.eq i]
  change _ = ((j (digitsAt c X i) (Forge.agent (c i) (X i).input .y):ℚ):ℝ)
  simp only [j,A,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]
  rfl

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

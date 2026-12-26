import Blooming.AngularSmallSenseTruth
import Blooming.PanelTipSize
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

open Trace (Flag)
open Angular.Fan (transport_sub transport_smul)

open Angular.Sense.Local
variable {s : ∀ i, Fin (dim (X i)) → Time}

open Cert.Ref
open Reference (truth)
variable (h : Trend ℱ c X truth)
include h

theorem measured_constant {f : Cert.Ref.X} (a : Reference.Valid f) :
    Near ℱ (precision X)
      (fun i => (Reference.measured a (Instrument.digits (c i) (X i).input):ℝ))
      (fun _ => Panel.eval truth f) (Panel.eval truth f) := by
  refine ⟨?_,tendsto_const_nhds,1,zero_le_one,Eventually.of_forall fun i => ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.axis_prec
      (fun _ => dist_nonneg) ?_
    intro i
    dsimp only
    rw [Real.dist_eq]
    exact Reference.measured_error a _
  rw [one_mul]
  exact (Reference.measured_error a _).trans (h.axis_eps i)

theorem match_rate {f : Cert.Ref.X} (a : Reference.Valid f) :
    Near ℱ (shift X) (fun i => Panel.eval (refAt c X i) f)
      (fun i => (Reference.measured a (Instrument.digits (c i) (X i).input):ℝ))
      (Panel.eval truth f) :=
  (h.eval_near a).trans (h.measured_constant a).aspect.symm

omit h in
theorem expansion (x : PhysicalTest.Point) :
    Panel.eval x Forge.kS - Panel.eval x Forge.kD =
      Panel.eval x Forge.cZero * Trial.sensor x (pt x Tangent.normal) := by
  change Panel.eval x Forge.kD + (Panel.eval x Forge.cZero * Trial.sensor x (pt x Tangent.normal)) - Panel.eval x Forge.kD = _
  exact add_sub_cancel_left _ _

theorem coefficient_rate :
    Near ℱ (shift X)
      (fun i => (rates (h.pos i) (X i).input).c₀ * Trial.sensor (refAt c X i)
        (pt (refAt c X i) Tangent.normal))
      (fun i => (rates (h.pos i) (X i).input).ks - (rates (h.pos i) (X i).input).kd)
      (Panel.eval truth Forge.kS - Panel.eval truth Forge.kD) := by
  have k := (h.match_rate Forge.kS_ok).sub (h.match_rate Forge.kD_ok)
  have y := ((Close.const ℱ (shift X) (pt truth Tangent.Y)).dot
    (h.axis_probe.aspect.symm.trans h.probe_near))
  have z := ((h.match_rate Forge.cZero_ok).symm.mul (Near.same _ y.left))
  have u : Near ℱ (shift X)
      (fun i => (rates (h.pos i) (X i).input).c₀ * Trial.sensor (refAt c X i)
        (pt (refAt c X i) Tangent.normal))
      (fun i => Panel.eval (refAt c X i) Forge.kS - Panel.eval (refAt c X i) Forge.kD)
      (Panel.eval truth Forge.kS - Panel.eval truth Forge.kD) := by
    refine z.change ?_ ?_ (expansion truth).symm
    · intro i
      apply congrArg (fun j => (rates (h.pos i) (X i).input).c₀ * j)
      change PanelB.q truth (pt (refAt c X i) Tangent.normal) = PanelB.q (refAt c X i) (pt (refAt c X i) Tangent.normal)
      simp only [Cert.Ref.PanelB.q,Cert.Ref.PanelB.Y]
    intro i
    rw [expansion]
    apply congrArg (fun j => Panel.eval (refAt c X i) Forge.cZero * j)
    change PanelB.q truth (pt (refAt c X i) Tangent.normal) = PanelB.q (refAt c X i) (pt (refAt c X i) Tangent.normal)
    simp only [Cert.Ref.PanelB.q,Cert.Ref.PanelB.Y]
  exact u.trans k

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

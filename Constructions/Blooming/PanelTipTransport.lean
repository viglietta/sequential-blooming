import Blooming.PanelTrial
import Blooming.AngularSmallSenseUpper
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
include g
theorem stepped (s : ∀ i, Fin (dim (X i)) → Time) :
    Close ℱ (precision X) (fun i => stage (refAt c X i) (tip4 (X i) (s i)))
      (fun i => knock (c i) (X i) (s i)) (pt v Tangent.tip) := by
  have y := Close.same (precision X) (g.tracked s)
  have r := ((g.axis_R.symm.dot y).trans (g.tip_change s).1).trans (g.axis_R.dot g.corner4)
  have d := ((g.axis_D.symm.dot y).trans (g.tip_change s).2).trans (g.axis_D.dot g.corner4)
  have a := Close.same (precision X) g.axis_R.right
  have b := Close.same (precision X) g.axis_D.right
  have m := Close.same (precision X) g.axis_probe.right
  have p := g.fixedR.1.right
  have u := g.fixedV.1.right
  have f := (fixedC (c:=c) (X:=X) (v:=v) (ℱ:=ℱ)).1.right
  have t := (Close.same (precision X) g.axis_S.right).rotation (Close.same _ u) (halves g.box).2.2
  have t' := (Close.same (precision X) f).rotation (Close.same _ p)
    (Panel.face_sign g.box).1.ne'
  have w := (t'.apply_turn (t.apply_turn a)).smul r
  have l := (t'.apply_turn (t.apply_turn b)).smul d
  refine ((w.add l).add (m.smul (g.reading s))).change ?_ ?_ ?_
  · intro i; exact at_slope (within (c:=c) (X:=X) i) _
  · intro i
    exact congrArg (fun q => q + tipS (X i) (s i) • pt (refAt c X i) Tangent.normal)
      (predicted (within (c:=c) (X:=X) i) (Forge.command (c i) (X i).input))
  rw [show ∀ p : Spatial.V, (0:ℝ) • p = 0 from fun _ => by simp,add_zero]
  exact predicted_initial g.box

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

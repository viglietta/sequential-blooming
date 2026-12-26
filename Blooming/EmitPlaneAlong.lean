import Blooming.PanelView
import Blooming.PanelTrio
import Blooming.AngularSmallSenseFrame
import Blooming.AngularSmallSenseFar
import Blooming.AngularSmallSenseUpper

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Trend
variable (g : Trend ℱ c X truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

open Cert.Ref.Tangent (normal)
theorem projected_value (b : Cert.Brackets bounds v) (p : V) :
    dot (arm v) p • pt v staff + dot (side v) p • pt v rope +
    dot (U v .c) p • pt v normal = stage v p := by
  rw [trio_stage b,stage_arm b,stage_side b,stage_normal b]
  rfl

include g
theorem rotated {P : α → V} {p : V}
    (a : Close ℱ (shift X) P (fun _ => p) p) :
    Close ℱ (shift X) (fun i => stage (refAt c X i) (P i))
      (fun _ => stage truth p) (stage truth p) := by
  have r := g.axis_R.aspect.symm.trans g.axis_nearR
  have d := g.axis_D.aspect.symm.trans g.axis_nearD
  have z := g.axis_S.aspect.symm.trans g.axis_nearS
  have x := (g.framed staff_ok).smul (r.dot a)
  have y := (g.framed rope_ok).smul (d.dot a)
  have t := (g.axis_probe.aspect.symm.trans g.probe_near).smul (z.dot a)
  exact ((x.add y).add t).change (fun i => projected_value (within (c:=c) (X:=X) i) _)
    (fun _ => projected_value g.box _) (projected_value g.box _)

theorem travel_tip (w : ∀ i, Viewing (X i) (s i)) {k : Nat} {p : V}
    (a : Close ℱ (shift X) (fun i => (X i).ptAt k) (fun _ => p) p) :
    Close ℱ (shift X) (fun i => viewed (X i) (s i) k)
      (fun _ => stage truth p) (stage truth p) := by
  have b := g.placed w (Close.same (precision X) a.left)
  exact (g.shadow s a.left b.left).trans (b.aspect.trans (g.rotated a))

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

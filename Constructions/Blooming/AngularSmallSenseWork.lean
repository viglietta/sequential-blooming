import Blooming.AngularSmallSenseLower
import Blooming.AngularSmallSenseContact
import Blooming.AngularSmallSenseCaps
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local
open Reference (truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

structure Work {z : ℚ} (h : Angular.Sense.Fine z (allowance z)) (x : Sample)
    (u : Fin (dim x) → Time) : Prop where
  first : Angular.Sense.Contact h x.input x.axes (body x) u (A x) (pos x 22)
    ((Angular.Sense.panel z x.input) .px) ((Angular.Sense.panel z x.input) .py) (lowCap z x.input)
  second : Angular.Sense.Contact h x.input x.axes (body x) u (A x) (pos x 23)
    ((Angular.Sense.panel z x.input) .rx) ((Angular.Sense.panel z x.input) .ry) (highCap z x.input)
  tip : Footprint h x.input x.axes (pos x 4)
    ((Angular.Sense.panel z x.input) .tx) ((Angular.Sense.panel z x.input) .ty)
  left : LowerSite x u (pos x 22) (gain x.input (body x) u x.axes)
  right : LowerSite x u (pos x 23) (gain x.input (body x) u x.axes)
  negative : gain x.input (body x) u x.axes < 0

end
end Bloom.Plan.MeshCert.Accuracy

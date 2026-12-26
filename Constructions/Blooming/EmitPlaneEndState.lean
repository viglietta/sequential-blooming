import Blooming.EmitPlaneWork
import Blooming.CornerApproachTargets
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
namespace Release
open Compact.Emit (register)
def EndState (x : Sample) :=
  ∀ y, Logic.Exit (register x.input) y →
    let u := Solid.put (time.rest (Route.set (register x.input) Route.work y))
      (x.specimen.index .R) time.finish
    0 < Local.height x truth u 4 ∧ Local.shade x truth u 4 < 0 ∧
      Contact.signedA x u 22 < 0 ∧ Contact.signedA x u 23 < 0
end Release
end
end Bloom.Plan.MeshCert.Accuracy

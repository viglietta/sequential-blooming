import Blooming.EmitPlanePass
import Blooming.PanelWork

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit (register)
open MeshCert Spatial
noncomputable section

def beforeC := Route.advance Route.read [.b,.d,.E,.B]

def ArrivalTips (x : MeshCert.Sample) :=
  (∀ y, Logic.Entry (register x.input) y → ∀ t : Time, 0 < t.val →
    Tips x.specimen.body (Solid.put (time.rest (Route.set (register x.input) beforeC y))
      (x.specimen.index .C) t)) ∧
  (allowed x.input .entry (current x) → ∀ t : Time, 0 < t.val →
    Tips x.specimen.body (Solid.put
      (frozen (register x.input) (current x) (chosen x.input) beforeC) (x.specimen.index .C) t))

def ExitTips (x : MeshCert.Sample) :=
  ∀ y, Logic.Exit (register x.input) y → ∀ t : Time, 0 < t.val →
    Tips x.specimen.body (Solid.put (time.rest (Route.set (register x.input) Route.work y))
      (x.specimen.index .R) t)

end
end Bloom.Plan.EmitPlane.Instrument.Forge

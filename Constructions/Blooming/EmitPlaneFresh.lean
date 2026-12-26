import Blooming.EmitPlaneValues
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open MeshCert (nodeFace outerList)
def radial (i : Bool) : E := if i then 788 else 831
def depth (i : Bool) : E := if i then 0 else 8
def width (i : Bool) : E := if i then -9/4096 else 0
def lift (i j l : Bool) :=
  Cert.V.scale (1/Cert.V.dot R (Cert.V.cross D S))
    (Cert.V.scale (radial i) (Cert.V.cross D S) + Cert.V.scale (depth j) (Cert.V.cross S R) +
      Cert.V.scale (width l) (Cert.V.cross R D))
def interior (u : Key) (i j l : Bool) :=
  (table u).2 - Cert.V.dot (table u).1 (lift i j l)
def clearTest (i j l : Bool) := outerList.all fun u => Cert.Expr.positive zone (interior u i j l)

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
theorem clear_ok (i j l : Bool) : clearTest i j l = true := by
  cases i <;> cases j <;> cases l <;> decide +kernel

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

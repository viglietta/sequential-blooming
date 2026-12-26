import Blooming.PanelMotion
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
namespace Motion
open Release (carried delta)
open Swivel (pole speed drive feed)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Angular.Sense (mark)
open Scale (eps nu)

open Spatial.Solid (put)
open Finish.Chain (idxP idxR R P Order)
open Pattern (number)
variable {x : Sample} {s : Fin (dim x) → Time}

open Cert.Ref (Pt F O)
def samples (p : Pt) :=
  let a := -Cert.V.dot normal p
  let b := Cert.V.dot (Cert.V.cross F normal) p
  let d := Cert.V.dot (Cert.V.cross F (Cert.V.cross F normal)) p
  Cert.Expr.positive bounds (20*a + b) &&
  Cert.Expr.positive bounds (401*a + 40*b - 2*d)

def panelPt (k : Nat) : Pt :=
  if k = 23 then Cert.Ref.Tangent.trim Still.other else Realize.Skyline.land (some .a) k - O

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
theorem samples_pass : (23 :: Contact.remains).all (fun k => samples (panelPt k)) = true := by
  decide +kernel

end Motion
end
end Bloom.Plan.MeshCert.Accuracy

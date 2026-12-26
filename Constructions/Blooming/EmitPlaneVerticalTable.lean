import Blooming.EmitPlaneVerticalWall

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Finish (body)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Wall
open Cert.Ref (Pt O)
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (rim)
open Pattern (W number)
open Finish (Quad Piece coefficient)
open Finish.Transit (Fixed ClockAt)
open Finish.Transit.GateV (state)
open Realize (Data)
open Trace (Flag)
open Contact (signedA lowOK headA)
variable {x : Sample} {p : ClockAt x}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

open Finish (gear steps trace pulseAt model)
open Finish.Code (action axis timeCode zero E)
open Cert.Ref.Panel (sub_pt)
abbrev all := Piece.whole
def shot := pulseAt state .V all

def transport (r : Fin 3) (j : Flag) (y : Pt) :=
  (steps (some j)).foldr (action state .V (timeCode all r)) y

def normal : Pt := Cert.Ref.unit (Cert.Ref.plane .c).N

def measure (k : ℕ) (r : Fin 3) : E :=
  let a := Finish.Code.axis .V
  let t := timeCode all r
  let b := transport r .Q zero
  let y := transport r .Q normal
  let d := transport r .a (model k - O)
  (1 + t*t*Cert.V.dot a a) * -(Cert.V.dot (y-b) (d-b))

def triangle (k : ℕ) (r : Fin 3) : E :=
  let f := measure k
  if r = 1 then 4*f 1 - f 0 - f 2 else f r

def passed :=
  (rim (some .a)).all fun k =>
    (List.finRange 3).all fun r =>
      if r = 0 ∧ (k = 22 ∨ k = 23) then true
      else Cert.Expr.positive bounds (triangle k r)

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 24000 in
theorem checked : passed = true := by decide +kernel
end Wall
end
end Bloom.Plan.MeshCert.Accuracy

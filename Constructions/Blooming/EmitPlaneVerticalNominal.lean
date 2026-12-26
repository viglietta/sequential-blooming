import Blooming.EmitPlaneVerticalTable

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
open Finish.Code (action timeCode zero E)
open Cert.Ref.Panel (sub_pt)

theorem transport_value (v : PhysicalTest.Point) (r : Fin 3) (j : Flag) (y : Pt) :
    pt v (transport r j y) = trace v (shot r) (some j) (pt v y) := by
  unfold transport trace
  generalize steps (some j) = l
  induction l with
  | nil => rfl
  | cons flag l ih =>
    rw [List.foldr_cons,List.foldr_cons,Finish.Code.eval_action,ih,Finish.Code.eval_time]
    rfl

def imageW (v : PhysicalTest.Point) (r : Fin 3) :=
  trace v (shot r) (some .Q)
def imageA (v : PhysicalTest.Point) (r : Fin 3) (k : ℕ) :=
  trace v (shot r) (some .a) (Finish.dest v k)

theorem measure_value (v : PhysicalTest.Point) (k : ℕ) (r : Fin 3) :
    eval v (measure k r) = denom (gear v .V) (all.atTime r).val *
      -(dot (imageW v r (pt v normal) - imageW v r 0) (imageA v r k - imageW v r 0)) := by
  let t := eval v (timeCode all r)
  let b := pt v (transport r .Q zero)
  let y := pt v (transport r .Q normal)
  let a := pt v (transport r .a (model k - O))
  change (((1:Int):ℝ) + t*t*Spatial.sq (pt v (Finish.Code.axis .V))) *
    -(dot (y-b) (a-b)) = _
  unfold t y a b
  rw [Int.cast_one,Finish.Code.eval_time,Finish.Code.pt_axis,transport_value,
    transport_value,transport_value,Finish.Code.pt_zero,sub_pt,denom,pow_two]
  rfl

theorem coeff_value (v : PhysicalTest.Point) (k : ℕ) (r : Fin 3) :
    eval v (triangle k r) = coefficient r (fun j => eval v (measure k j)) := by
  unfold triangle coefficient
  split
  · change ((4:Int):ℝ) * eval v (measure k 1) - eval v (measure k 0) - eval v (measure k 2) = _
    rw [Int.cast_ofNat]
  rfl

theorem reference_positive (box : Cert.Brackets bounds v) {k : ℕ} (h : k ∈ rim (some .a))
    (r : Fin 3) (n : ¬ (r = 0 ∧ (k = 22 ∨ k = 23))) :
    0 < coefficient r (fun j => eval v (measure k j)) := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp checked k h) r (by simp)
  rw [ite_eq_right n] at a
  rw [←coeff_value]
  exact Cert.Expr.pos Cert.realRoot box a
end Wall
end
end Bloom.Plan.MeshCert.Accuracy

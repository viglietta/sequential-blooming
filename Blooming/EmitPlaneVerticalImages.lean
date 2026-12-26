import Blooming.EmitPlaneVerticalNominal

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

def carryW (x : Sample) (p : ClockAt x) (r : Fin 3) (y : V) :=
  x.specimen.follow (shot r) (Pattern.fixedRoute .Q)
    (x.specimen.body.action.place (position x p (all.atTime r)) x.specimen.tail y)

def carryA (x : Sample) (r : Fin 3) (k : ℕ) :=
  x.specimen.follow (shot r) (Pattern.fixedRoute .a) (x.ptAt k)

def reading (x : Sample) (p : ClockAt x) (k : ℕ) (r : Fin 3) :=
  let b := carryW x p r 0
  let y := carryW x p r (x.specimen.body.plane (number W))
  denom ((body x).hinge (x.specimen.index .V)).w (all.atTime r).val *
    -(dot (y-b) (carryA x r k-b) - x.specimen.body.offset (number W))

theorem exact_reading (m : Finish.Transit.Fixed x state p) (k : ℕ) (r : Fin 3) :
    reading x p k r = value x p k (all.atTime r) := by
  let s : Fin (x.specimen.n+16) → Time := position x p (all.atTime r)
  have u : Realize.Shows x.specimen (shot r) s := Finish.Transit.clocked m .V (all.atTime r)
  have a (y : V) : x.specimen.body.world s (number W) y = carryW x p r y := by
    change x.specimen.body.world s (x.specimen.face .guard) y = _
    rw [Solid.world,x.specimen.guard_path,Action.append]
    exact x.specimen.on_route s _ u .Q (by decide) _
  have q : x.specimen.body.world s (headA x) (x.specimen.node k) = carryA x r k :=
    x.specimen.on_route s _ u .a (by decide) _
  change _ = _ * -x.specimen.body.signed s (headA x) (number W) (x.specimen.node k)
  rw [←Contact.at_image,Contact.checkAt,Contact.normalAt,q,a,a]
  rfl

variable (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (s : ∀ i, ClockAt (X i))
include h box

theorem carried (r : Fin 3) {P : α → V} {y : V} (m : Tendsto P ℱ (𝓝 y)) :
    Tendsto (fun i => carryW (X i) (s i) r (P i)) ℱ (𝓝 (imageW v r y)) := by
  have d : Tendsto (fun i => mag (P i)) ℱ (𝓝 (mag y)) := (Realize.tend_dot m m).sqrt
  have u := (Finish.full h box).tail.mul (d.const_add 1)
  rw [zero_mul] at u
  have t : Tendsto (fun i => (X i).specimen.body.action.place
      (position (X i) (s i) (all.atTime r)) (X i).specimen.tail (P i) - P i) ℱ (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u (fun _ => dist_nonneg) ?_
    intro i
    dsimp only
    apply (Realize.dist_le_mag ..).trans
    erw [sub_zero]
    exact Realize.chain_motion ..
  have y := t.add m
  simp only [sub_add_cancel,zero_add] at y
  exact Finish.travel h box (shot r) (l:=Pattern.fixedRoute .Q) (by decide) y

theorem reading_limit (k : Fin 30) (r : Fin 3) :
    Tendsto (fun i => reading (X i) (s i) k.val r) ℱ (𝓝 (eval v (measure k.val r))) := by
  have n := Contact.normalW h box
  rw [Cert.Ref.Panel.delta,Contact.risePt,Cert.Ref.Panel.add_pt,add_sub_cancel_left] at n
  have q : Tendsto (fun i => carryA (X i) r k.val) ℱ (𝓝 (imageA v r k.val)) :=
    Finish.travel h box (shot r) (l:=Pattern.fixedRoute .a) (by decide) (Finish.old_limit h box k)
  have b := carried h box s r (tendsto_const_nhds (x:=(0:V)))
  have a := (Realize.tend_dot ((carried h box s r n).sub b) (q.sub b)).sub (Contact.levelW h box)
  rw [sub_zero] at a
  have t := ((Finish.gear_limit h box (j:=.V) (by decide)).const_mul
    ((all.atTime r).val^2)).const_add 1
  rw [measure_value]
  exact t.mul a.neg
end Wall
end
end Bloom.Plan.MeshCert.Accuracy

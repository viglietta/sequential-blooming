import Blooming.CornerApproachSetting
import Blooming.CornerExitVBands
import Blooming.PanelFour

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

variable {n : ℕ} {d : Solid n} {i : Fin n} {f e : Fin (n+1)}

private theorem moving (s : Setting n) (h : i ∈ d.tree.path f) (y : V) :
    ∃ a, ∀ t : Time, d.world (put s i t) f y =
      d.world s (d.tree.parent i) ((d.hinge i).act t.val a) := by
  obtain ⟨r,next,q⟩ := d.tree.split h
  refine ⟨d.action.place s r y,fun t => ?_⟩
  rw [Solid.world,q,Action.append,outside s i (d.tree.prior i)]
  change d.action.place _ _ (d.action.act i (put s i t i) (d.action.place _ r y)) = _
  rw [outside s i next,show put s i t i = t by simp [put]]
  rfl

private theorem spin (a b y : V) (k : ℝ) (u : Hinge) :
    Quad (fun t => denom u.w t.val *
      -(dot (u.act t.val a - u.act t.val b) (y - u.act t.val b) - k)) := by
  obtain ⟨l,m,n,r⟩ := Finish.scaled u.w (u.origin-y) (a-b) (dot (a-b) (b-u.origin)+k)
  refine ⟨l,m,n,fun t => ?_⟩
  dsimp only at r ⊢
  rw [←r,Hinge.act,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,
    ←sub_sub,dot_minus,dot_turn,dot_swap _ (turn u.w t.val (a-b))]
  simp only [dot_minus]
  ring

theorem signed_quad (s : Setting n) (h : i ∈ d.tree.path f) (k : i ∉ d.tree.path e) (y : V) :
    Quad (fun t => denom (d.hinge i).w t.val * -d.signed (put s i t) e f y) := by
  obtain ⟨a,l⟩ := moving s h (d.plane f)
  obtain ⟨b,m⟩ := moving s h 0
  obtain ⟨z,v⟩ := d.onto s (d.tree.parent i) (d.world s e y)
  obtain ⟨p,q,r,u⟩ := spin a b z (d.offset f) (d.hinge i)
  refine ⟨p,q,r,fun t => ?_⟩
  dsimp only at u ⊢
  have w : d.world (put s i t) e y = d.world s e y := outside s i k y t
  rw [←u,←Contact.at_image,Contact.checkAt,Contact.normalAt,l,m,w,←v,Contact.paired]

def position (x : Sample) (p : ClockAt x) (t : Time) := put p (x.specimen.index .V) t

def value (x : Sample) (p : ClockAt x) (k : ℕ) (t : Time) :=
  denom ((body x).hinge (x.specimen.index .V)).w t.val * -signedA x (position x p t) k

theorem quadratic (x : Sample) (p : ClockAt x) (k : ℕ) : Quad (value x p k) := by
  apply signed_quad (d:=body x) (f:=number W) (e:=number (Pattern.label .a)) (i:=x.specimen.index .V)
    p _ _ (x.ptAt k)
  · exact (Finish.exposed x.specimen W .V (by decide)).mpr (by decide : Flag.V ∈ Finish.steps (some .Q))
  exact fun h => (by decide : Flag.V ∉ Finish.steps (some .a))
    ((Finish.exposed x.specimen (Pattern.label .a) .V (by decide)).mp h)
end Wall
end
end Bloom.Plan.MeshCert.Accuracy

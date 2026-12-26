import Blooming.PanelSwivelTail
import Blooming.EmitPlaneGain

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
namespace Vertical
open Realize (Data)
open Trace (Flag Compute)
open Cert.Ref.Tangent (Y D4)
open Angular.Sense.Local (pos)
open Trend (Viewing carry)
open Spatial.Solid (put)
open Release (normalB)
variable {x : Sample} {s : Fin (dim x) → Time}
set_option maxHeartbeats 600000

def sweep (x : Sample) (s : Fin (dim x) → Time) (t : Time) :=
  put s (x.specimen.index .V) t

def spin (x : Sample) (j : Flag) := ((body x).hinge (x.specimen.index j)).w
def axis (x : Sample) := dir (spin x .V)
def length (x : Sample) := mag (spin x .V)
def link (x : Sample) (s : Fin (dim x) → Time) (k : ℕ) :=
  ((body x).hinge (x.specimen.index .Q)).act 1 (carry x s (pos x k))
def first (x : Sample) (s : Fin (dim x) → Time) (k : ℕ) :=
  turn (spin x .C) 1 (cross (axis x) (link x s k - x.ptAt 26))
def second (x : Sample) (s : Fin (dim x) → Time) (k : ℕ) :=
  turn (spin x .C) 1 (cross (axis x) (cross (axis x) (link x s k - x.ptAt 26)))

theorem opened (w : Viewing x s) (t : Time) (k : ℕ) :
    viewed x (sweep x s t) k =
      ((body x).hinge (x.specimen.index .C)).act 1
        (((body x).hinge (x.specimen.index .V)).act t.val (link x s k)) := by
  let z := fun j => (sweep x s t (x.specimen.index j)).val
  have m (j : Flag) (h : j ≠ .V) : z j = (s (x.specimen.index j)).val := by
    have n : x.specimen.index j ≠ x.specimen.index .V := by
      simp [Realize.Data.index,h]
    dsimp only [z,sweep,put]
    erw [ite_eq_right n]
  have a : z .P = 0 := (m .P (by decide)).trans w.1
  have r : z .R = 0 := (m .R (by decide)).trans w.2.1
  have v : z .V = t.val := by
    dsimp only [z,sweep,put]
    erw [ite_eq_left (show x.specimen.index .V = x.specimen.index .V from rfl)]
  have l : z .C = 1 := (m .C (by decide)).trans w.2.2.2.1
  have f : z .Q = 1 := (m .Q (by decide)).trans w.2.2.2.2
  have e := x.specimen.on_route (sweep x s t) z (fun _ => rfl) .Q (by decide)
    (carry x s (pos x k))
  simp only [Data.follow,Pattern.fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,a,r,v,l,f,
    Hinge.initial] at e
  rw [Swivel.seen,sweep,Swivel.carry_free (by decide : Trace.Flag.V ≠ .guard)]
  exact e

private theorem increment (u : Hinge) (a p d : V) (j : ℝ) (h : Spatial.sq d = 1) :
    u.act 1 (a + turn d j (p-a)) - u.act 1 p =
      (2*j/(1+j^2)) • turn u.w 1 (cross d (p-a)) +
      (2*j^2/(1+j^2)) • turn u.w 1 (cross d (cross d (p-a))) := by
  rw [Hinge.act,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,
    show a + turn d j (p-a) - p = turn d j (p-a) - (p-a) by abel]
  conv => lhs;arg 3;lhs;rw [turn,denom,h,mul_one]
  rw [add_assoc,add_sub_cancel_left,turn_plus,turn_smul,turn_smul]

theorem movement (w : Viewing x s) (h : 0 < Spatial.sq (spin x .V)) (t : Time) (k : ℕ) :
    let j := t.val * length x
    viewed x (sweep x s t) k - viewed x s k =
      (2*j/(1+j^2)) • first x s k + (2*j^2/(1+j^2)) • second x s k := by
  have a : viewed x s k =
      ((body x).hinge (x.specimen.index .C)).act 1 (link x s k) :=
    (Swivel.seen s k).trans (Trend.view w _)
  have b := x.specimen.at_fan (fun _ => t.val) .V (.inl rfl) (link x s k)
  change ((body x).hinge (x.specimen.index .V)).act t.val (link x s k) =
    x.ptAt 26 + turn (spin x .V) t.val (link x s k - x.ptAt 26) at b
  have e (p : V) : turn (spin x .V) t.val p = turn (axis x) (t.val * length x) p := by
    rw [axis,length,←turn_scale,reconstruct h]
  rw [opened w,a,b,e]
  exact increment _ _ _ _ _ (dir_unit h)
end Vertical
end
end Bloom.Plan.MeshCert.Accuracy

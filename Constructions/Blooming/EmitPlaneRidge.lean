import Blooming.EmitPlaneDisplacement
import Blooming.EmitPlaneEndState
import Blooming.PanelSwivelPoint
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
open Swivel (pole)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Angular.Sense (mark)
open Scale (eps nu)

open Spatial.Solid (put)
open Finish.Chain (idxP idxR R P Order)
open Pattern (number)
variable {x : Sample} {s : Fin (dim x) → Time}

def run (x : Sample) (s : Fin (dim x) → Time) (t : Time) := put s (x.specimen.index .R) t
def pivot (x : Sample) := Swivel.joint x (R x) (P x)
def angle (x : Sample) (t : Time) := t.val * Swivel.speed x .R

theorem moves (x : Sample) : x.specimen.index .R ∈ (body x).tree.path (W x) := by
  change x.specimen.index .R ∈ x.specimen.body.tree.path (x.specimen.face .guard)
  rw [Realize.Data.guard_path]
  apply List.mem_append_left
  change x.specimen.index .R ∈ x.specimen.body.tree.path (number (Pattern.label .Q))
  rw [x.specimen.table.fixed,Pattern.tree_path]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem support (h : Working x s) (p : V) :
    (body x).action.place s ((body x).tree.path ((body x).tree.parent (x.specimen.index .R))) p = p := by
  have a : (s (idxP x)).val = 0 := h.viewing.1
  erw [show x.specimen.index .R = idxR x from rfl,Finish.Chain.parentR]
  have e : (body x).tree.path (idxP x).succ = [idxP x] := by
    change x.specimen.body.tree.path (number (Pattern.label .P)) = _
    rw [x.specimen.table.fixed,Pattern.tree_path]; rfl
  rw [e]
  change ((body x).hinge (idxP x)).act (s (idxP x)).val p = p
  rw [a,Hinge.initial]

theorem root_turn {n : ℕ} {d : Solid n} {s : Fin n → Time} {j : Fin n}
    {w : Fin (n+1)} (m : j ∈ d.tree.path w)
    (e : ∀ p, d.action.place s (d.tree.path (d.tree.parent j)) p = p)
    (h : (s j).val = 0) (t : Time) (p : V) :
    d.world (put s j t) w p = (d.hinge j).act t.val (d.world s w p) := by
  obtain ⟨v,next,eq⟩ := d.tree.split m
  rw [Solid.world,Solid.world,eq,Action.append,Action.append,outside s _ (d.tree.prior _),e,e]
  change (d.hinge j).act (put s j t j).val (d.action.place (put s j t) v p) =
    (d.hinge j).act t.val ((d.hinge j).act (s j).val (d.action.place s v p))
  rw [outside s j next,show put s j t j = t by simp [put],h,Hinge.initial]

theorem rotate (h : Working x s) (o : Order x) (t : Time) (p : V) :
    viewW x (run x s t) p = twist (pivot x) (angle x t) (viewW x s p) :=
  (root_turn (moves x) (support h) h.viewing.2.1 t p).trans (Swivel.aroundR o _ _)

theorem fixed (s : Fin (dim x) → Time) (t : Time) (k : ℕ) :
    ptA x (run x s t) k = ptA x s k := by
  have e : x.specimen.index .R ∉ (body x).tree.path (A x) := by
    change x.specimen.index .R ∉ x.specimen.body.tree.path (number (Pattern.label .a))
    rw [x.specimen.table.fixed,Pattern.tree_path]
    simp [Pattern.route,Pattern.fixedRoute,Realize.Data.index]
  exact outside s _ e _ t

theorem high (h : Working x s) (t : Time) :
    run x s t (Contact.high x) = time.finish := by
  have e : Contact.high x ≠ x.specimen.index .R := by
    simp [Contact.high,Realize.Data.index]
  simp only [run,put]
  split
  · contradiction
  exact h .B

theorem shiftA (h : Working x s) (o : Order x) (t : Time) (k : ℕ) :
    let n := moveAxis x s (wallNormal x)
    let a := ptA x s k - pivot x
    Contact.signedA x (run x s t) k - Contact.signedA x s k =
      delta (angle x t) (dot (cross pole n) a) (dot (cross pole (cross pole n)) a) := by
  have e : moveAxis x (run x s t) (wallNormal x) =
      turn pole (angle x t) (moveAxis x s (wallNormal x)) := by
    rw [moveAxis,rotate h o,rotate h o,twist,twist,add_sub_add_left_eq_sub,
      turn_diff,sub_sub_sub_cancel_right]
    rfl
  change sgA x (run x s t) k - sgA x s k = _
  change (dot (wallNormal x) (rawA x (run x s t) k) - wallOffset x) -
    (dot (wallNormal x) (rawA x s k) - wallOffset x) = _
  rw [position,position,e,fixed,rotate h o,carried,sub_sub_sub_cancel_right,add_sub_cancel_left]

end Release
end
end Bloom.Plan.MeshCert.Accuracy

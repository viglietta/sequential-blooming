import Blooming.AngularSmallSenseMotions
import Blooming.PanelMapped
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

namespace ReturnQ
open PhysicalLock (Frame)
open Trace (Compute)

private theorem avoid {n : ℕ} (k : ℕ) (p : k ≤ n) :
    Sum.inl Trace.Flag.Q ∉ Pattern.segment (n:=n) k p := by
  induction k with
  | zero => simp [Pattern.segment]
  | succ k ih => simp [Pattern.segment,ih]

abbrev idxQ (x : Sample) := x.specimen.index .Q
abbrev idxC (x : Sample) := x.specimen.index .C
abbrev trig (x : Sample) (u : Fin (dim x) → Time) :=
  gain x.input (body x) u x.axes

def frame (x : Sample) (r : stages x.input) :
    Frame (body x) r (idxQ x) where
  a := A x
  b := Local.W x
  probe := pos x 22
  gain := trig x (time.rest r)
  away := by
    unfold body A idxQ Realize.Data.index
    erw [x.specimen.table.fixed,tree_path]
    simp [Pattern.route,fixedRoute]
  suffix := x.specimen.tail
  after := by
    simp [Realize.Data.tail,idxQ,Realize.Data.index,avoid]
  path := by
    have g : (body x).tree.path (Local.W x) =
        (body x).tree.path (idxQ x).succ ++ x.specimen.tail := x.specimen.guard_path
    rw [g,(body x).tree.step,List.append_assoc]
    rfl

theorem normal (x : Sample) (r : stages x.input) :
    (frame x r).N = beam x.input (body x) (time.rest r) := by
  have q (p : V) : (frame x r).R p = mapW x.input (body x) (time.rest r) p :=
    (Trend.carry_eq _ _ _).symm
  unfold Frame.N
  erw [q,q]
  rfl

theorem before (x : Sample) (r : stages x.input) :
    (frame x r).gap time.start = gapAt x (time.rest r) 22 := by
  unfold Frame.gap
  erw [time.initial]
  rfl

theorem parent (x : Sample) :
    (body x).tree.parent (idxQ x) = x.specimen.face .V := by
  unfold body idxQ Realize.Data.index
  rw [x.specimen.table.fixed,tree_parent]
  rfl

theorem parent_at {u : Fin (dim x) → Time} (b : Trend.Viewing x u) (p : V) :
    (body x).world u ((body x).tree.parent (idxQ x)) p =
      ((body x).hinge (idxC x)).act 1 p := by
  rw [parent]
  let z := fun j => (u (x.specimen.index j)).val
  have e := x.specimen.on_route u z (fun _ => rfl) .V (by decide) p
  have a : z .P = 0 := b.1
  have r : z .R = 0 := b.2.1
  have m : z .V = 0 := b.2.2.1
  have l : z .C = 1 := b.2.2.2.1
  simp only [Data.follow,Pattern.fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,a,r,m,l,
    Hinge.initial] at e
  exact e

private theorem invert (a : Hinge) (y : V) :
    turn a.w (-1) (a.act 1 y - a.act 1 0) = y := by
  have r (p : V) : a.act (-1) (a.act 1 p) = p := by
    simpa only [neg_neg] using a.undo (-1) p
  have e := congrArg₂ (fun p q : V => p-q) (r y) (r 0)
  simp only [Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,sub_zero] at e ⊢
  exact e

theorem parent_inverse {r : stages x.input} (k : Compute (Angular.Sense.flags x.input r)) :
    (frame x r).p = turn ((body x).hinge (idxC x)).w (-1)
      ((body x).world (time.rest r) (A x) (pos x 22) -
       ((body x).hinge (idxC x)).act 1 0) := by
  have h : ((body x).hinge (idxC x)).act 1 (frame x r).p =
      (body x).world (time.rest r) (A x) (pos x 22) := by
    rw [←parent_at (station_rest (x:=x) k).view]
    exact (body x).common _ _ _ _
  rw [←h,invert]

end ReturnQ
end
end Bloom.Plan.MeshCert.Accuracy

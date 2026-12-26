import Blooming.AngularSmallSenseQFrame
import Blooming.AngularSmallSenseKick
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Pattern Angular.Sense.Local
open Reference (truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

open ReturnQ
open Trace (Compute)
namespace Trend
variable (h : Trend ℱ c X truth)
variable {r : ∀ i, stages (X i).input}
variable (k : ∀ i, Compute (Angular.Sense.flags (X i).input (r i)))

theorem wing (x : Sample) : ((body x).hinge (idxC x)).w =
    vector (x.specimen.plane (some .C)) (x.specimen.plane (some .R)) := by
  change vector _ ((body x).plane ((body x).tree.parent (idxC x))) = _
  unfold body idxC Realize.Data.index
  rw [x.specimen.table.fixed,tree_parent]
  rfl

theorem inverse_plate (b : Cert.Brackets bounds truth) :
    turn (vector (U truth .C) (U truth .P)) (-1)
      (pt truth (Tangent.trim Tangent.D4)) = pt truth ReturnQ.p := by
  have a : vector (U truth .C) (U truth .P) = Panel.W truth .C := (Panel.w_pt truth .C).symm
  rw [a,Panel.W_C b,turn_scale,neg_one_mul,ReturnQ.p,Panel.axis_pt truth (Panel.unitF truth)]
  rfl

theorem lift_plate (b : Cert.Brackets bounds truth) :
    vector (U truth .c) (Realize.middle truth) = pt truth ReturnQ.w := by
  rw [(halves b).2.1]
  rfl

include h

theorem pin_c :
    Tendsto (fun i => ((body (X i)).hinge (idxC (X i))).w) ℱ
      (𝓝 (vector (U truth .C) (U truth .P))) :=
  (tend_vector (fixedC (c:=c) (X:=X)).1.left h.fixedR.1.left
    (Panel.face_sign h.box).1.ne').congr' (Eventually.of_forall fun i => (wing (X i)).symm)

theorem pin_q :
    Tendsto (fun i => ((body (X i)).hinge (idxQ (X i))).w) ℱ (𝓝 (pt truth ReturnQ.w)) := by
  rw [←lift_plate h.box]
  exact (tend_vector h.fixedQ.1.left h.fixedV.1.left (halves h.box).2.2).congr'
    (Eventually.of_forall fun i => ((X i).specimen.spine_axis (j:=.Q) (.inr rfl)).symm)

theorem offset_q :
    Tendsto (fun i => cross ((body (X i)).hinge (idxQ (X i))).w
      ((body (X i)).hinge (idxQ (X i))).origin) ℱ (𝓝 0) := by
  have a := (offset_bound h.fixedQ.1 h.fixedV.1 h.fixedQ.2 h.fixedV.2 (halves h.box).2.2).left
  apply a.congr'
  filter_upwards with i
  let d := body (X i)
  let q := idxQ (X i)
  change _ = cross (vector (d.plane q.succ) (d.plane (d.tree.parent q))) (d.pin q)
  rw [Spatial.vector,left_scale,double_cross,d.child,d.parent]
  unfold q d
  rw [ReturnQ.parent]
  rfl

include k
theorem parent_limit :
    Tendsto (fun i => (frame (X i) (r i)).p) ℱ (𝓝 (pt truth ReturnQ.p)) := by
  have b := h.backing (s:=fun i => time.rest (r i))
    (fun i => (station_rest (x:=X i) (k i)).base) h.corner22.left
  have t := by_close (j:=.C) (k:=.R) (by decide) rfl (fixedC (c:=c) (X:=X))
    h.fixedR (Panel.face_sign h.box).1.ne' (Close.const _ _ 0)
  have z : Tendsto (fun i => ((body (X i)).hinge (idxC (X i))).act 1 0) ℱ (𝓝 0) := by
    have m := t.left
    rw [show ∀ u : V, turn u 1 0 = 0 from fun _ => by ext <;> simp [turn,cross]] at m
    exact m
  have u := ((Close.same (precision X) h.pin_c).smul (Near.const _ _ (-1))).apply_turn
    (Close.same _ (b.left.sub z))
  have p := u.left
  rw [sub_zero,turn_as,inverse_plate h.box] at p
  apply p.congr'
  filter_upwards with i
  rw [turn_as]
  exact (parent_inverse (x:=X i) (k i)).symm

omit k in
theorem wall_limit :
    Tendsto (fun i => (frame (X i) (r i)).N) ℱ (𝓝 (U truth .c)) := by
  have a := h.carried h.wallNormal.left (fun i => time.rest (r i))
  have b := h.carried (P:=fun _ => 0) tendsto_const_nhds (fun i => time.rest (r i))
  have c := a.sub b
  rw [sub_zero] at c
  refine c.congr' (Eventually.of_forall fun i => ?_)
  exact (ReturnQ.normal _ _).symm

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

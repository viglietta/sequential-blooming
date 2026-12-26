import Blooming.AngularSmallSenseDelta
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

namespace Trend
variable (h : Trend ℱ c X truth)
include h
theorem shiftedShotR (w : Placed ℱ c X s) :
    Close ℱ (shift X) (fun i => viewQ (X i) (s i) (X i).axes.R)
      (fun _ => stage truth (arm truth)) (stage truth (arm truth)) :=
  (w h.axis_R).aspect.trans ((h.framed staff_ok).change
    (fun i => (stage_arm (within i)).symm)
    (fun _ => (stage_arm h.box).symm) (stage_arm h.box).symm)

theorem shiftedShotD (w : Placed ℱ c X s) :
    Close ℱ (shift X) (fun i => viewQ (X i) (s i) (X i).axes.D)
      (fun _ => stage truth (side truth)) (stage truth (side truth)) :=
  (w h.axis_D).aspect.trans ((h.framed rope_ok).change
    (fun i => (stage_side (within i)).symm)
    (fun _ => (stage_side h.box).symm) (stage_side h.box).symm)

theorem shiftedShotS (w : Placed ℱ c X s) :
    Close ℱ (shift X) (fun i => viewQ (X i) (s i) (X i).axes.S)
      (fun _ => pt truth Tangent.normal) (pt truth Tangent.normal) :=
  ((w h.axis_S).aspect.change (fun _ => rfl) (fun i => stage_normal (within i))
    (stage_normal h.box)).trans (h.axis_probe.aspect.symm.trans h.probe_near)

theorem orbit (w : Placed ℱ c X s) (a : ∀ i, Base (X i) (s i)) :
    View ℱ X s ∧ SheetQ ℱ c X truth s := by
  have u := h.shiftedShotS w
  have k := h.wallNormal.trans h.axis_nearS.symm
  have m : Close ℱ (precision X) (fun i => vectorQ (X i) (s i))
      (fun i => pt (refAt c X i) Tangent.normal) (pt truth Tangent.normal) :=
    ((w h.axis_S).sub (with_offset w)).change (fun _ => rfl)
      (fun i => (sub_zero _).trans (stage_normal (within i)))
      ((sub_zero _).trans (stage_normal h.box))
  exact ⟨⟨a,(with_offset w).aspect,h.shiftedShotR w,h.shiftedShotD w,
    (k.forward (s:=s) h.shift_zero u.left).trans u,u⟩,
    ⟨a,m,(m.dot (with_offset w)).change (fun _ => rfl) (fun _ => by simp [dot]) (by simp [dot])⟩⟩

theorem shifted_work (w : Placed ℱ c X s) (a : ∀ i, Base (X i) (s i)) :
    ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Work f (X i) (s i) := by
  obtain ⟨j,p⟩ := h.orbit w a
  have l := j.hit h sight22 range22 h.side22 (Still.tipSeat truth h.box).2.2
  have r := j.hit h sight23 range23 h.side23 (Still.other_trim truth h.box).2.2
  filter_upwards [l,r,h.fourth,p.twin h,
    (j.down h).left.eventually (gt_mem_nhds (by norm_num : (-1:ℝ)<0))] with i b d e m n f
  exact ⟨⟨(b f).1,m.1⟩,⟨(d f).1,m.2⟩,e f,(b f).2,(d f).2,n⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.AngularSmallSenseFrame
import Blooming.AngularSmallSenseVary
import Blooming.PanelView
import Blooming.AngularSmallSenseCaps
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

theorem shotR (w : ∀ i, Viewing (X i) (s i)) :
    Close ℱ (shift X) (fun i => viewQ (X i) (s i) (X i).axes.R)
      (fun _ => stage truth (arm truth)) (stage truth (arm truth)) :=
  (h.placed w h.axis_R).aspect.trans ((h.framed staff_ok).change
    (fun i => (stage_arm (within i)).symm)
    (fun _ => (stage_arm h.box).symm) (stage_arm h.box).symm)

theorem shotD (w : ∀ i, Viewing (X i) (s i)) :
    Close ℱ (shift X) (fun i => viewQ (X i) (s i) (X i).axes.D)
      (fun _ => stage truth (side truth)) (stage truth (side truth)) :=
  (h.placed w h.axis_D).aspect.trans ((h.framed rope_ok).change
    (fun i => (stage_side (within i)).symm)
    (fun _ => (stage_side h.box).symm) (stage_side h.box).symm)

theorem shotS (w : ∀ i, Viewing (X i) (s i)) :
    Close ℱ (shift X) (fun i => viewQ (X i) (s i) (X i).axes.S)
      (fun _ => pt truth Tangent.normal) (pt truth Tangent.normal) :=
  ((h.placed w h.axis_S).aspect.change (fun _ => rfl) (fun i => stage_normal (within i))
    (stage_normal h.box)).trans (h.axis_probe.aspect.symm.trans h.probe_near)

theorem window (w : ∀ i, Viewing (X i) (s i)) (a : ∀ i, Base (X i) (s i)) :
    View ℱ X s ∧ SheetQ ℱ c X truth s := by
  have u := h.shotS w
  have k := h.wallNormal.trans h.axis_nearS.symm
  exact ⟨⟨a,(h.home w).aspect,h.shotR w,h.shotD w,
    (k.forward (s:=s) h.shift_zero u.left).trans u,u⟩,
    ⟨a,h.normal_Q w,h.shift_Q w⟩⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

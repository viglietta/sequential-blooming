import Blooming.AngularSmallSenseLanding
import Blooming.AngularSmallSenseWindowQ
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

theorem fourth : ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)),
      Footprint f (X i).input (X i).axes ((X i).ptAt 4)
        (approx (c i) (X i) .tx) (approx (c i) (X i) .ty) := by
  have r := h.axis_nearR.dot h.side4
  have d := h.axis_nearD.dot h.side4
  rw [sight4.1] at r
  rw [sight4.2] at d
  exact h.track (P:=fun i => (X i).ptAt 4) r d (fun _ => rfl) (fun _ => rfl) range4.1 range4.2

theorem work (w : ∀ i, Viewing (X i) (s i)) (a : ∀ i, Base (X i) (s i)) :
    ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Work f (X i) (s i) := by
  obtain ⟨j,p⟩ := h.window w a
  have l := j.hit h sight22 range22 h.side22 (Still.tipSeat truth h.box).2.2
  have r := j.hit h sight23 range23 h.side23 (Still.other_trim truth h.box).2.2
  filter_upwards [l,r,h.fourth,p.twin h,
    (j.down h).left.eventually (gt_mem_nhds (by norm_num : (-1:ℝ)<0))] with i b d e m n f
  exact ⟨⟨(b f).1,m.1⟩,⟨(d f).1,m.2⟩,e f,(b f).2,(d f).2,n⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

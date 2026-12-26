import Blooming.AngularSmallSenseQLimit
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

include h k

theorem first_view : View ℱ X (fun i => time.rest (r i)) :=
  (h.window (fun i => (station_rest (x:=X i) (k i)).view)
    (fun i => (station_rest (x:=X i) (k i)).base)).1

theorem push_q :
    Tendsto (fun i => cross ((body (X i)).hinge (idxQ (X i))).w
      ((frame (X i) (r i)).p - ((body (X i)).hinge (idxQ (X i))).origin)) ℱ
      (𝓝 (cross (pt truth ReturnQ.w) (pt truth ReturnQ.p))) := by
  have l := (tend_cross h.pin_q (h.parent_limit k)).sub h.offset_q
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards with i
  rw [cross_sub]

theorem gain_q_held :
    Tendsto (fun i => (frame (X i) (r i)).gain) ℱ (𝓝 (-1)) :=
  ((h.first_view k).down h).left

theorem ramp :
    Tendsto (fun i => (frame (X i) (r i)).linear) ℱ (𝓝 (Panel.eval truth ReturnQ.l)) := by
  have d := (h.gain_q_held k).neg.mul (tend_dot (h.wall_limit (r:=r)) (h.push_q k))
  rw [neg_neg,one_mul] at d
  exact d

theorem acceleration_q :
    Tendsto (fun i => (frame (X i) (r i)).quadratic) ℱ (𝓝 (Panel.eval truth ReturnQ.j)) := by
  have d := (h.gain_q_held k).mul
    (tend_dot (h.wall_limit (r:=r)) (tend_cross h.pin_q (h.push_q k)))
  rw [neg_one_mul] at d
  exact d

omit k in
theorem size_q :
    Tendsto (fun i => Spatial.sq ((body (X i)).hinge (idxQ (X i))).w)
      ℱ (𝓝 (Panel.eval truth ReturnQ.r)) := by
  have e := tend_dot h.pin_q h.pin_q
  exact e

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

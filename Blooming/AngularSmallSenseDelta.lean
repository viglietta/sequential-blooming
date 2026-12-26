import Blooming.EmitPlaneMetric
import Blooming.AngularSmallSensePose
import Blooming.AngularSmallSenseReady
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
variable (h : Trend ℱ c X truth) {K : ℝ}
include h

theorem generated_scale (i : α) : (X i).t = τ (c i) (X i).input := by
  rw [Sample.t,h.eq i];rfl

theorem tau_zero : Tendsto (precision X) ℱ (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.shift_zero
  · exact fun i => (shift_bounds (X i)).1
  exact fun i => (shift_bounds (X i)).2.1.trans (shift_bounds (X i)).2.2

theorem shifted_zero (b : 0 ≤ K) {f : α → ℝ}
    (e : ∀ i, |f i| ≤ K * (τ (c i) (X i).input)^6) :
    Near ℱ (precision X) f (fun _ => 0) 0 := by
  have m (i : α) : |f i| ≤ K*|precision X i| := by
    rw [abs_of_nonneg (show 0 ≤ precision X i from (shift_bounds (X i)).1)]
    unfold precision
    rw [h.generated_scale]
    exact e i
  refine ⟨?_,tendsto_const_nhds,K,b,Eventually.of_forall fun i => by rw [sub_zero];exact m i⟩
  have u := (tendsto_const_nhds (x:=K)).mul h.tau_zero.abs
  rw [abs_zero,mul_zero] at u
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun _ => dist_nonneg) (fun i => by rw [Real.dist_eq,sub_zero];exact m i)

theorem displaced (b : 0 ≤ K) (m : ∀ i, Dock.Nearby (X i) (c i) K (s i)) :
    Placed ℱ c X s := by
  choose y w d using m
  unfold Dock.Offset at d
  choose e u v a eq using d
  have r : Close ℱ (precision X) e (fun _ => 0) 0 :=
    ⟨h.shifted_zero b u,h.shifted_zero b v,h.shifted_zero b a⟩
  intro P Q p t
  exact ((h.placed w t).add r).change (fun i => (eq i _).symm)
    (fun _ => add_zero _) (add_zero _)

omit h in
theorem with_offset (y : Placed ℱ c X s) :
    Close ℱ (precision X) (fun i => (body (X i)).world (s i) (origin (X i).input) 0)
      (fun _ => 0) 0 := by
  exact (y (Close.const _ _ 0)).change (fun _ => rfl) (fun _ => stage_zero _) (stage_zero _)

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.AngularSmallSenseClose
import Blooming.PanelTrend
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

namespace Trend
variable (s : Trend ℱ c X v)
include s

theorem axis_eps (i : α) :
    Scale.dyadic (Instrument.digits (c i) (X i).input) ≤ |(X i).t ^ 6| := by
  have e : (X i).t = (step (c i) (X i).input:ℝ) := by rw [Sample.t,s.eq i]; rfl
  rw [e]
  exact ((le_mul_of_one_le_left (Scale.dyadic_pos _).le (by norm_num)).trans
    (Instrument.digits_bound (s.pos i) (X i).input)).trans (le_abs_self _)

theorem axis_prec :
    Tendsto (fun i => Scale.dyadic (Instrument.digits (c i) (X i).input)) ℱ (𝓝 0) :=
  precision_limit (Eventually.of_forall s.pos) (step_limit (fun i => (X i).input) (Eventually.of_forall s.pos) s.tend)

theorem axis_R : Close ℱ (fun i => (X i).t^6) (fun i => (X i).axes.R)
    (fun i => arm (Trial.base (c i) (X i).input)) (arm v) := by
  refine axis_pair s.past.align.radial ?_ ?_ s.axis_prec s.axis_eps
  · intro i
    change dir (real (X i).seed.R) = _
    rw [s.eq i]
    exact (directions (c i) _).1
  intro i
  change Normalized (real (X i).seed.R) _
  rw [s.eq i]
  exact (norm_output (c i) _).1

theorem axis_D : Close ℱ (fun i => (X i).t^6) (fun i => (X i).axes.D)
    (fun i => side (Trial.base (c i) (X i).input)) (side v) := by
  refine axis_pair s.past.align.depth ?_ ?_ s.axis_prec s.axis_eps
  · intro i
    change dir (real (X i).seed.D) = _
    rw [s.eq i]
    exact (directions (c i) _).2.1
  intro i
  change Normalized (real (X i).seed.D) _
  rw [s.eq i]
  exact (norm_output (c i) _).2.1

theorem axis_S : Close ℱ (fun i => (X i).t^6) (fun i => (X i).axes.S)
    (fun i => U (Trial.base (c i) (X i).input) .c) (U v .c) := by
  refine axis_pair s.past.align.height ?_ ?_ s.axis_prec s.axis_eps
  · intro i
    change dir (real (X i).seed.S) = _
    rw [s.eq i]
    exact (directions (c i) _).2.2.1
  intro i
  change Normalized (real (X i).seed.S) _
  rw [s.eq i]
  exact (norm_output (c i) _).2.2.1

theorem axis_C : Close ℱ (fun i => (X i).t^6) (fun i => front (X i).seed)
    (fun i => U (Trial.base (c i) (X i).input) .C) (U v .C) := by
  refine axis_pair s.past.front ?_ ?_ s.axis_prec s.axis_eps
  · intro i; rw [s.eq i]; exact (directions (c i) _).2.2.2
  intro i
  rw [s.eq i]
  exact (norm_output (c i) _).2.2.2

theorem measured_axis {e : Cert.Ref.X} (ok : Reference.Valid e) :
    Near ℱ (fun i => (X i).t^6)
      (fun i => (Reference.sample ok (Instrument.digits (c i) (X i).input)
        (Forge.agent (c i) (X i).input) : ℝ))
      (fun i => Panel.eval (Trial.base (c i) (X i).input) e)
      (Panel.eval v e) := by
  let a := fun i => Forge.agent (c i) (X i).input
  refine ⟨Reference.sample_limit (a:=a) ok s.box s.root (fun i => Forge.agent_ok (c i) _) s.axis_prec,
    Reference.continuity (a:=a) s.box s.root ok,1,zero_le_one,Eventually.of_forall fun i => ?_⟩
  rw [one_mul]
  exact (Reference.sample_error ok _ (Forge.agent_ok (c i) _)).trans (s.axis_eps i)

theorem axis_probe : Close ℱ (fun i => (X i).t^6) (fun i => real (X i).seed.probe)
    (fun i => pt (Trial.base (c i) (X i).input) Tangent.normal) (pt v Tangent.normal) := by
  have e : (fun i => real (X i).seed.probe) = fun i =>
      real (Forge.rawProbe (Instrument.digits (c i) (X i).input) (Forge.agent (c i) (X i).input)) := by
    funext i
    rw [s.eq i]
    rfl
  rw [e]
  exact ⟨s.measured_axis Reference.nx,s.measured_axis Reference.ny,s.measured_axis Reference.nz⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

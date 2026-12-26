import Blooming.AngularSmallSenseGuard
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

namespace Trend
open Reference (truth)
variable (h : Trend ℱ c X truth)
include h

theorem eval_near {f : Cert.Ref.X} (a : Reference.Valid f) :
    Near ℱ (shift X) (fun i => Panel.eval (Trial.base (c i) (X i).input) f)
      (fun _ => Panel.eval truth f) (Panel.eval truth f) :=
  Near.evaluate (a:=fun i => Trial.base (c i) (X i).input) h.box h.root_near a

theorem probe_near : Close ℱ (shift X) (fun i => real (X i).seed.probe)
    (fun _ => pt truth Tangent.normal) (pt truth Tangent.normal) :=
  h.axis_probe.aspect.trans
    ⟨h.eval_near Reference.nx,h.eval_near Reference.ny,h.eval_near Reference.nz⟩

theorem axis_nearR : Close ℱ (shift X) (fun i => (X i).axes.R)
    (fun _ => arm truth) (arm truth) := by
  refine h.axis_R.aspect.change (fun _ => rfl) (fun i => ?_) rfl
  rw [(start _).1,(start truth).1]

theorem anchorD : Close ℱ (shift X) (fun i => pt (Trial.base (c i) (X i).input) Tangent.D4)
    (fun _ => pt truth Tangent.D4) (pt truth Tangent.D4) := by
  exact ⟨h.eval_near (f:=Tangent.D4.x) (by unfold Reference.Valid;decide +kernel),
    h.eval_near (f:=Tangent.D4.y) (by unfold Reference.Valid;decide +kernel),
    h.eval_near (f:=Tangent.D4.z) (by unfold Reference.Valid;decide +kernel)⟩

theorem axis_nearS : Close ℱ (shift X) (fun i => (X i).axes.S)
    (fun _ => U truth .c) (U truth .c) := by
  have t := ((h.axis_R.aspect.symm.trans h.axis_nearR).cross h.anchorD).unit
    (Panel.face_sign h.box).2.2.2.1
  exact h.axis_S.aspect.trans (t.change (fun i => (Panel.rawChild _).symm)
    (fun _ => (Panel.rawChild _).symm) (Panel.rawChild _).symm)

theorem axis_nearD : Close ℱ (shift X) (fun i => (X i).axes.D)
    (fun _ => side truth) (side truth) :=
  h.axis_D.aspect.trans ((h.axis_S.aspect.symm.trans h.axis_nearS).cross
    (h.axis_R.aspect.symm.trans h.axis_nearR))

theorem wall_near : Close ℱ (shift X) (fun i => real (X i).seed.guard.1)
    (fun _ => U truth .c) (U truth .c) := by
  have t := (h.axis_nearS.sub (h.axis_nearR.zero_smul (h.knob_near .r))).sub
    (h.axis_nearD.zero_smul (h.knob_near .d))
  exact t.change (fun i => (h.raw_weight i).symm) (by simp) (by simp)

theorem wall_offset : Near ℱ (shift X) (fun i => ((X i).seed.guard.2:ℝ))
    (fun _ => 0) 0 :=
  h.offset_close.aspect.trans (h.knob_near .offset)

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

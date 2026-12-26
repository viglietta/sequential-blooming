import Blooming.AngularSmallSenseFirst
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense
open EmitPlane
open Cert.Ref
open Cert.Ref.Panel (U pt eval)
open Tangent
namespace Still
open Trial (ev)
variable (x : Point)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem span :
    dot (cross (U x .c) (pt x edge)) (pt x D4) = mag (cross (pt x edge) (pt x D4)) := by
  have cyclic (a b c : V) : dot (cross a b) c = dot a (cross b c) := by
    simp [cross,dot];ring
  have z (a : V) : dot (Spatial.dir a) a = mag a := by
    rw [Spatial.dir,dot_left,show dot a a = _ from (mag_sq a).symm,one_div]
    by_cases h : mag a = 0
    · simp [h]
    field_simp
  rw [cyclic,Panel.rawChild,z]

theorem beam (h : Cert.Brackets bounds x) :
    Trial.predicted 0 x = pt x tip := by
  rw [Trial.project,v0 x h,Correct.arm,Correct.leg,Correct.R,Correct.D,
    Trial.lifted,Trial.lifted,Trial.lifted,Trial.lifted,Panel.cross_pt,Panel.unit_pt,Panel.cross_pt,
    ←Panel.rawChild x,span,tip,Panel.axis_pt x (Panel.unitF x),Panel.axis_pt x (Panel.unitF x),Panel.axis_pt x (Panel.unitF x),Panel.add_pt,Panel.scale_pt,
    Panel.scale_pt,Panel.dot_eval,Panel.norm_eval,Panel.cross_pt,turn_plus,turn_smul,turn_smul]

theorem match_zero (h : Cert.Brackets bounds x) (a : Tangent.Zero x) :
    Correct.readings (fun _ => 0) x = 0 := by
  have v₀ : Trial.sensor x (pt x tip) = 0 := a.1
  have v₁ : Trial.edge x (pt x tip) = 0 := a.2.1
  have v₂ : dot (cross (pt x Cert.Ref.F) (pt x Tangent.normal)) (pt x (trim D4)) = 0 := a.2.2
  funext j
  change Correct.readings 0 x j = 0
  cases j
  · rw [Trial.ordinate,beam x h,v₀]
    simp
  · rw [Trial.excess,beam x h,v₁]
    simp
  · rw [Trial.velocity,cap x h,Trial.derivative,v₂]
    simp

end Still

theorem stationary :
    Correct.readings (fun _ => 0) Reference.truth = 0 :=
  Still.match_zero _ Reference.at_root.1 Reference.at_root.2

end
end Bloom.Plan.MeshCert.Accuracy

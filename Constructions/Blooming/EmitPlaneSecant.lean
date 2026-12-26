import Blooming.PanelTrio
import Blooming.AngularSmallSenseStill
namespace Bloom.Plan.MeshCert.Accuracy.Secant
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Cert.Ref.Tangent (trim D4 E0 tip Y)
open Realize (arm)
open Reference (truth)
open Trend (stage)
noncomputable section
variable {v : PhysicalTest.Point}
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open Cert.Ref.Panel

theorem at_four (h : Cert.Brackets bounds v) : stage v (pt v D4) = pt v tip := by
  rw [Trend.stage_ref h,←oldD,tip_eq h]

theorem at_six (h : Cert.Brackets bounds v) : stage v (pt v E0) = pt v Forge.eOne := by
  rw [Trend.stage_ref h,W_C h,W_c h,turn_scale,one_mul,turn_scale,Forge.eOne,axis_pt v (unitF v)]
  apply congrArg
  apply Spatial.axis
  rw [Cert.Ref.Tangent.edge,unit_pt,Spatial.dir,left_scale]
  simp [cross,mul_comm]

def cut (v : PhysicalTest.Point) :=
  eval v (Cert.V.dot Cert.Ref.Tangent.normal E0 /
    Cert.V.dot Cert.Ref.Tangent.normal (D4-E0))

theorem at_trim (h : Cert.Brackets bounds v) :
    stage v (pt v (trim D4)) = pt v Forge.eOne - cut v • (pt v tip - pt v Forge.eOne) := by
  have e (w : V) (x y : V) (z : ℝ) :
      turn w 1 (x-z • (y-x)) = turn w 1 x - z • (turn w 1 y - turn w 1 x) := by
    rw [←turn_diff,turn_smul,←turn_diff]
  rw [trim,sub_pt,scale_pt,sub_pt,←at_four h,←at_six h,stage,e,e]
  rfl

theorem change_sensor (v : PhysicalTest.Point) (x y : V) (z : ℝ) :
    Trial.sensor v (x-z • (y-x)) =
      Trial.sensor v x - z*(Trial.sensor v y - Trial.sensor v x) := by
  rw [Trial.sensor,dot_minus,dot_right,dot_minus];rfl

theorem change_edge (v : PhysicalTest.Point) (x y : V) (z : ℝ) :
    Trial.edge v (x-z • (y-x)) =
      Trial.edge v x - z*(Trial.edge v y - Trial.edge v x) := by
  simp only [Trial.edge,dot_minus,dot_right]
  ring

theorem cut_ne : 1 + cut truth ≠ 0 := by
  let e := 1+Cert.V.dot Cert.Ref.Tangent.normal E0 /
    Cert.V.dot Cert.Ref.Tangent.normal (D4-E0)
  have m : 0 < eval truth e * eval truth e :=
    Cert.Expr.pos Cert.realRoot Reference.at_root.1 (e:=e*e) (by decide +kernel)
  have t : ((1:Int):ℝ) + cut truth ≠ 0 := left_ne_zero_of_mul m.ne'
  rwa [Int.cast_one] at t

theorem exact_slope :
    -(Trial.edge truth (stage truth (pt truth (trim D4))) -
      Trial.edge truth (stage truth (pt truth D4))) /
      (Trial.sensor truth (stage truth (pt truth (trim D4))) -
       Trial.sensor truth (stage truth (pt truth D4))) = eval truth Forge.cZero := by
  have b := Reference.at_root
  have u : Trial.sensor truth (pt truth tip) = 0 := b.2.1
  have w : Trial.edge truth (pt truth tip) = 0 := b.2.2.1
  rw [at_four b.1,at_trim b.1,change_sensor,change_edge,u,w]
  change _ = -Trial.edge truth (pt truth Forge.eOne) / Trial.sensor truth (pt truth Forge.eOne)
  have id (r : ℝ) : r - cut truth * (0-r) - 0 = (1+cut truth)*r := by ring
  simp only [id]
  rw [← mul_neg,mul_div_mul_left _ _ cut_ne]

end
end Bloom.Plan.MeshCert.Accuracy.Secant

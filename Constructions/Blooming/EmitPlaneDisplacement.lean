import Blooming.PanelSwivel
import Blooming.EmitPlaneSecant

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Release
open Swivel (pole)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Angular.Sense (mark)
open Scale (eps nu)

def twist (z : V) (u : ℝ) (p : V) := z + turn pole u (p-z)
def delta (u a b : ℝ) := (2*u*a + 2*u^2*b) / (1+u^2)
def normalB := pt truth L - eval truth m • pole

theorem turned (u : ℝ) (x p : V) :
    dot (turn pole u x) p = dot x p +
      delta u (dot (cross pole x) p) (dot (cross pole (cross pole x)) p) := by
  rw [dot_swap,turn,dot_plus,dot_plus,dot_right,dot_right,dot_swap p,dot_swap p,dot_swap p,
    denom,Swivel.unit,mul_one]
  unfold delta
  ring

theorem carried (u : ℝ) (z n a p : V) :
    dot (turn pole u n) (a - twist z u p) =
      dot n (a-p) + delta u (dot (cross pole n) (a-z)) (dot (cross pole (cross pole n)) (a-z)) := by
  rw [twist,←sub_sub,dot_minus,dot_turn,turned]
  simp only [dot_minus]
  ring

theorem score_sub (a b : V) :
    Trial.edge truth a - Trial.edge truth b = dot (a-b) normalB := by
  rw [normalB,dot_minus,dot_right,dot_swap (a-b),dot_minus,dot_swap (a-b),dot_minus]
  unfold Trial.edge Swivel.pole
  ring

theorem edge_step (u : ℝ) (z p : V) :
    Trial.edge truth (twist z u p) - Trial.edge truth p =
      delta u (dot (cross pole (p-z)) normalB) (dot (cross pole (cross pole (p-z))) normalB) := by
  rw [score_sub,twist,show z + turn pole u (p-z) - p = turn pole u (p-z) - (p-z) by abel,
    dot_swap,dot_minus,dot_swap,dot_swap normalB,turned,add_sub_cancel_left]

theorem stationary : dot (cross pole (pt truth tip)) normalB = 0 := by
  have d : dot (pt truth Y) (pt truth tip) = 0 := Reference.at_root.2.1
  have e : dot (pt truth Y) pole = 0 := by
    rw [Cert.Ref.Tangent.Y,Swivel.pole,show pt truth Cert.Ref.F = _ from Cert.Ref.PanelB.direction truth]
    norm_num [dot,pt,vec,Cert.Expr.point,Cert.Expr.eval]
  have t (a b c : V) : dot a (cross b c) = dot (cross a b) c := by simp [dot,cross];ring
  rw [normalB,dot_minus,dot_right,dot_swap _ pole,dot_perp,mul_zero,sub_zero,Cert.Ref.Tangent.L,
    Cert.Ref.Panel.cross_pt,dot_swap,t,show pt truth Cert.Ref.F = pole from rfl,double_cross,e,
    show dot pole pole = 1 from Swivel.unit,zero_smul,one_smul,zero_sub]
  have s (x y : V) : dot (-x) y = -dot x y := by simp [dot];ring
  rw [s,d,neg_zero]
theorem sensor_step (u : ℝ) (z p : V) :
    Trial.sensor truth (twist z u p) - Trial.sensor truth p =
      delta u (dot (cross pole (p-z)) (pt truth Y))
        (dot (cross pole (cross pole (p-z))) (pt truth Y)) := by
  rw [Trial.sensor,Trial.sensor,←dot_minus,twist,
    show z + turn pole u (p-z) - p = turn pole u (p-z) - (p-z) by abel,
    dot_minus,dot_swap,dot_swap (pt truth Y),turned,add_sub_cancel_left]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem rapid : 850 < dot (cross pole (pt truth tip)) (pt truth Y) := by
  have b := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=Cert.V.dot (Cert.V.cross Cert.Ref.F tip) Y - 850) (by decide +kernel)
  change 0 < dot (cross pole (pt truth tip)) (pt truth Y) - ((850:ℤ):ℝ) at b
  rwa [Int.cast_ofNat,sub_pos] at b

theorem left : dot (cross pole (pt truth normal))
    (pt truth (Cert.Ref.Tangent.trim D4)) = 0 := Reference.at_root.2.2.2

theorem right : dot (cross pole (pt truth normal))
    (pt truth (Cert.Ref.Tangent.trim Still.other)) < 2 := by
  have b := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=2 - Cert.V.dot (Cert.V.cross Cert.Ref.F normal) (Cert.Ref.Tangent.trim Still.other))
    (by decide +kernel)
  change 0 < ((2:ℤ):ℝ) - dot (cross pole (pt truth normal))
    (pt truth (Cert.Ref.Tangent.trim Still.other)) at b
  rwa [Int.cast_ofNat,sub_pos] at b
end Release
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.AngularSmallSenseProbe
import Blooming.AngularSmallSenseFar
import Blooming.Axis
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

open Cert.Ref.Axes (Slot probes tick probes_fit)
open Trend (stage stage_arm stage_side)
open Cert.Ref.Tangent (D4 trim normal)

def Sight (p : V) (j k : Slot) :=
  dot (stage truth (arm truth)) p = target j ∧ dot (stage truth (side truth)) p = target k

theorem sight22 : Sight (pt truth (trim D4)) .px .py := by
  constructor
  · rw [stage_arm Reference.at_root.1,dot_swap];rfl
  rw [side,stage_side Reference.at_root.1,dot_swap];rfl

theorem sight23 : Sight (pt truth (trim Still.other)) .rx .ry := by
  constructor
  · rw [stage_arm Reference.at_root.1,dot_swap];rfl
  rw [side,stage_side Reference.at_root.1,dot_swap];rfl

theorem sight4 :
    dot (arm truth) (pt truth D4) = target .tx ∧
    dot (side truth) (pt truth D4) = target .ty := by
  have p := Reference.at_root.1
  have t : stage truth (pt truth D4) = pt truth Tangent.tip := by
    rw [Trend.stage_ref p,←Panel.oldD,Panel.tip_eq p]
  have m (y : V) : dot y (pt truth D4) = dot (pt truth Tangent.tip) (stage truth y) := by
    rw [←t,stage,stage,dot_turn,dot_turn,dot_swap]
  constructor
  · rw [m,stage_arm p];rfl
  rw [m,side,stage_side p];rfl

def Inside (j k : Slot) := (922 < target j ∧ target j < 932) ∧
    (22 < target k ∧ target k < 26)

theorem target_range (j : Slot) :
    (tick j:ℝ)-1 ≤ target j*10^9 ∧ target j*10^9 ≤ (tick j:ℝ)+1 := by
  have t := probes_fit Reference.at_root.1 j
  change (Axes.near j).Holds (target j * (Cert.grid:ℝ)) at t
  norm_num [Axes.near,Cert.Box.Holds,Cert.grid] at t
  constructor <;> linarith only [t]

theorem range22 : Inside .px .py := by
  have a := target_range .px
  have b := target_range .py
  norm_num only [tick,Int.cast_ofNat] at a b
  unfold Inside
  constructor <;> constructor <;> linarith only [a,b]
theorem range23 : Inside .rx .ry := by
  have a := target_range .rx
  have b := target_range .ry
  norm_num only [tick,Int.cast_ofNat] at a b
  unfold Inside
  constructor <;> constructor <;> linarith only [a,b]
theorem range4 : |target .tx| < 5000 ∧ |target .ty| < 5000 := by
  have a := target_range .tx
  have b := target_range .ty
  norm_num only [tick,Int.cast_ofNat] at a b
  rw [abs_lt,abs_lt]
  constructor <;> constructor <;> linarith only [a,b]

end
end Bloom.Plan.MeshCert.Accuracy

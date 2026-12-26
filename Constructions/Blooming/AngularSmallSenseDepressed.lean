import Blooming.AngularSmallSensePitch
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

namespace Dock
variable {K : ℝ} {d : α → ℝ} {y : ∀ i, Fin (dim (X i)) → Time}
variable {e : α → V} (a : Adjustment ℱ X s y d e)
variable (h : Trend ℱ c X truth) (w : ∀ i, Trend.Viewing (X i) (y i))
variable (b : ∀ i, Base (X i) (s i))
include a h w

theorem restQ : Close ℱ (precision X) (fun i => viewQ (X i) (s i) 0)
    (fun _ => 0) 0 := by
  have m := a.exact_turn (P:=fun _ => 0) (h.home w)
  exact m.change (fun _ => rfl) (fun _ => twist_zero _) rfl

theorem tiltQ : Close ℱ (precision X) (fun i => vectorQ (X i) (s i))
    (fun i => twist (d i) (field (c i) (X i))) (pt truth Tangent.normal) := by
  have m := a.exact_turn (P:=fun i => (X i).axes.S) (h.placed w h.axis_S)
  refine (m.sub (restQ a h w)).change (fun _ => rfl) ?_ ?_
  · intro i
    rw [sub_zero,Trend.stage_normal (Trend.within i)]
    rfl
  rw [sub_zero,Trend.stage_normal h.box]

include b

theorem focused : View ℱ X s := by
  have u := a.rough (P:=fun i => (X i).axes.S) (h.shotS w)
  have k := h.wallNormal.trans h.axis_nearS.symm
  exact ⟨b,(restQ a h w).aspect,
    a.rough (P:=fun i => (X i).axes.R) (h.shotR w),
    a.rough (P:=fun i => (X i).axes.D) (h.shotD w),
    (k.forward (s:=s) h.shift_zero u.left).trans u,u⟩

theorem change_level :
    ∀ᶠ i in ℱ, d i = swing (c i) (X i) → 1 ≤ curveA (c i) (X i) →
      |levelQ (X i) (s i) 22 - (lowCap (c i) (X i).input +
        drop (curveA (c i) (X i)) (curveB (c i) (X i)))| ≤
        fault (c i) (X i).input (allowance (c i)) / 2 := by
  have n := tiltQ a h w
  have off : Near ℱ (precision X) (fun i => shiftQ (X i) (s i)) (fun _ => 0) 0 := (n.dot (restQ a h w)).change (fun _ => rfl) (fun _ => show _ = (0:ℝ) by simp [dot])
    (by simp [dot])
  have tot := (n.dot ((h.backing b h.corner22.left).trans h.corner22)).sub off
  have m := h.axis_probe.dot h.corner22
  filter_upwards [simple_error h tot (by norm_num : (0:ℝ)<4),
    simple_error h m (by norm_num : (0:ℝ)<4)] with i y z rt av
  have s₁ : |levelQ (X i) (s i) 22 -
      (dot (field (c i) (X i)) (Trial.anchor (c i) (X i).input) +
        drop (curveA (c i) (X i)) (curveB (c i) (X i)))| ≤
        fault (c i) (X i).input (allowance (c i))/4 := by
    rw [place_level,←depth_at _ _ av,←rt]
    simpa only [sub_zero,twist] using y
  have l := (Past.cap_points (X i)).1
  rw [l,h.eq i] at z
  change |lowCap (c i) (X i).input -
      dot (field (c i) (X i)) (Trial.anchor (c i) (X i).input)| ≤ _ at z
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp z,abs_le.mp s₁]

end Dock
end
end Bloom.Plan.MeshCert.Accuracy

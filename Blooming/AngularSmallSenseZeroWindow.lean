import Blooming.AngularSmallSenseCoordinates
import Blooming.AngularSmallSenseBoxLimit
import Blooming.AngularSmallSenseFrame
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

namespace View
open Trend (stage)
open Cert.Ref.Panel (relative)
open Cert.Ref.Tangent (normal)

def baseGuard := node 0-O
def radial0 := Cert.V.dot Trend.staff baseGuard
def depth0 := Cert.V.dot Trend.rope baseGuard
def signed0 := Cert.V.dot Tangent.normal baseGuard

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem zero_test :
    Local.fits (-20000) 20000 radial0 = true ∧
    Local.fits (-20000) 20000 depth0 = true ∧
    Cert.Expr.positive bounds (-signed0 - 1) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

variable (j : View ℱ X s) (h : Trend ℱ c X truth)
include j h

theorem mapped0 {G : α → V} {p q : V}
    (r : Tendsto G ℱ (𝓝 p)) (a : Close ℱ (shift X) (fun i => viewQ (X i) (s i) (G i))
    (fun _ => q) q) :
    Tendsto (fun i => dot (G i) (rawA (X i) (s i) 0)) ℱ (𝓝 (dot q (relative truth 0))) := by
  have b : Tendsto (fun i => (X i).ptAt 0) ℱ (𝓝 (relative truth 0)) :=
    (h.past.legacy h.box).corners 0 (by decide)
  have d := tend_dot (j.transport h r a).left
    ((h.backing j.base b).left.sub (j.anchor h).left)
  rw [sub_zero] at d
  exact d.congr' (Eventually.of_forall fun i => (position _ _ _ _).symm)

theorem wall0 :
    Tendsto (fun i => sgA (X i) (s i) 0) ℱ (𝓝 (dot (pt truth Tangent.normal) (relative truth 0))) := by
  have a := (j.mapped0 h h.wallNormal.left j.normal).sub h.wallOffset.left
  rw [sub_zero] at a
  exact a

theorem far : ∀ᶠ i in ℱ, Local.Far (X i) (rawA (X i) (s i) 0) := by
  have r : Panel.eval truth radial0 = dot (stage truth (arm truth)) (relative truth 0) := by
    rw [Trend.stage_arm h.box];rfl
  have d : Panel.eval truth depth0 = dot (stage truth (side truth)) (relative truth 0) := by
    rw [side,Trend.stage_side h.box];rfl
  filter_upwards [Local.eventually h.box zero_test.1 r (j.mapped0 h h.axis_nearR.left j.radial),
    Local.eventually h.box zero_test.2.1 d (j.mapped0 h h.axis_nearD.left j.depth)] with i u v
  norm_num only [Int.cast_neg,Int.cast_ofNat] at u v
  exact ⟨abs_le.mpr u,abs_le.mpr v⟩

theorem positive :
    ∀ᶠ i in ℱ, 1 ≤ gainA (X i) (s i) * sgA (X i) (s i) 0 := by
  have p : 0 < -dot (pt truth Tangent.normal) (relative truth 0) - ((1:ℤ):ℝ) :=
    Cert.Expr.pos Cert.realRoot h.box zero_test.2.2
  rw [Int.cast_one] at p
  exact ((j.down h).left.mul (j.wall0 h)).eventually
    (le_mem_nhds (by rw [neg_one_mul];exact sub_pos.mp p))

end View
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.EmitPlaneVertical
import Blooming.EmitPlaneSite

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
namespace Vertical
open Realize (Data)
open Trace (Flag Compute)
open Cert.Ref.Tangent (Y D4)
open Angular.Sense.Local (pos)
open Trend (Viewing carry)
open Spatial.Solid (put)
open Release (normalB)
variable {x : Sample} {s : Fin (dim x) → Time}
set_option maxHeartbeats 600000

open Cert.Ref.Panel (W)
open Realize (tend_cross tend_dot betaTurn smallTurn)

theorem positive : 0 < betaTurn truth := (Cert.Ref.Panel.face_sign Reference.at_root.1).2.2.2.2

theorem mag_ref : mag (betaTurn truth • arm truth) = betaTurn truth := by
  rw [mag_scale positive,mag_unit (show Spatial.sq (arm truth) = 1 from Cert.Ref.Panel.unitE truth),mul_one]

def firstRef (p : V) := turn (W truth .C) 1
  (cross (arm truth) (turn (arm truth) (smallTurn truth) p))

def secondRef (p : V) := turn (W truth .C) 1
  (cross (arm truth) (cross (arm truth) (turn (arm truth) (smallTurn truth) p)))

variable (g : Trend ℱ c X truth) (s : ∀ i, Fin (dim (X i)) → Time)
include g

theorem pole_limit :
    Tendsto (fun i => spin (X i) .V) ℱ (𝓝 (betaTurn truth • arm truth)) :=
  (g.past.flight g.box).hinges .V (.inl rfl)

theorem length_limit :
    Tendsto (fun i => length (X i)) ℱ (𝓝 (betaTurn truth)) := by
  rw [←mag_ref]
  exact (tend_dot (pole_limit g) (pole_limit g)).sqrt

theorem axis_limit : Tendsto (fun i => axis (X i)) ℱ (𝓝 (arm truth)) := by
  have u : betaTurn truth • arm truth ≠ (0:V) := by
    intro e
    have m := mag_ref
    rw [e,show mag (0:V) = 0 by simp [mag,Spatial.sq,dot]] at m
    exact positive.ne m
  have m := Realize.tend_dir (pole_limit g) u
  rw [dir_scale positive, Realize.unit_dir (show Spatial.sq (arm truth) = 1 from Cert.Ref.Panel.unitE truth)] at m
  exact m

theorem coefficients {k : ℕ} {p : V}
    (h : Tendsto (fun i => (X i).ptAt k) ℱ (𝓝 p)) :
    Tendsto (fun i => first (X i) (s i) k) ℱ (𝓝 (firstRef p)) ∧
    Tendsto (fun i => second (X i) (s i) k) ℱ (𝓝 (secondRef p)) := by
  have f := g.past.flight g.box
  have b := f.step (fun _ => 1) (j:=.Q) (.inr rfl) (g.towards s h)
  rw [one_mul] at b
  have t : Tendsto (fun i => link (X i) (s i) k) ℱ
      (𝓝 (turn (arm truth) (smallTurn truth) p)) := b
  have a := f.endpoints 26 (by decide)
  rw [Realize.corner26] at a
  have h := tend_cross (axis_limit g) (t.sub a)
  rw [cross_sub,cross_smul,cross_self,smul_zero,sub_zero] at h
  have l : Tendsto (fun i => spin (X i) .C) ℱ (𝓝 (W truth .C)) := f.fixed.axes .C (by decide)
  exact ⟨Realize.rotation l 1 h,Realize.rotation l 1 (tend_cross (axis_limit g) h)⟩
end Vertical
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.EmitPlaneVerticalDial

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
open Trend (refAt stage)
open Cert.Ref.Tangent (tip trim)
variable {z : ℚ}

theorem components {b : α → ℝ}
    (t : Near ℱ (shift X) b (fun _ => 0) 0) :
    Near ℱ (shift X) (fun i => 2*b i/(1+(b i)^2)) (fun _ => 0) 0 ∧
    Near ℱ (shift X) (fun i => 2*(b i)^2/(1+(b i)^2)) (fun _ => 0) 0 := by
  have d := (Near.const ℱ (shift X) 1).add (t.mul t)
  have p : (1:ℝ) + 0*0 ≠ 0 := by norm_num
  have n := Near.const ℱ (shift X) 2
  exact ⟨((n.mul t).div d p).change (fun _ => by rw [pow_two]) (fun _ => by simp) (by simp),
    ((n.mul (t.mul t)).div d p).change (fun _ => by rw [pow_two]) (fun _ => by simp) (by simp)⟩

variable (g : Trend ℱ c X truth) {s : ∀ i, Fin (dim (X i)) → Time}
include g

theorem target (w : ∀ i, Viewing (X i) (s i)) (u : α → ℝ)
    {k : ℕ} {p : V}
    (m : Close ℱ (shift X) (fun i => (X i).ptAt k) (fun _ => p) p) :
    Close ℱ (shift X)
      (fun i => viewed (X i) (sweep (X i) (s i) (clock (X i) (c i) (u i))) k)
      (fun _ => stage truth p) (stage truth p) := by
  have t := Swivel.angle_small (a:=fun i => progress (X i) (c i) (u i)) g (fun i => by
    have e := range (X i) (g.pos i) (u i)
    rw [abs_of_nonneg e.1]
    exact e.2.trans (le_abs_self _))
  have b := g.travel_tip w m
  obtain ⟨a,d⟩ := coefficients g s m.left
  have j := (Close.same _ a).zero_smul (components t).1
  have l := (Close.same _ d).zero_smul (components t).2
  have q := b.add (j.add l)
  simp only [add_zero] at q
  apply change_left q
  filter_upwards [room g] with i h
  rw [←eq_sub_iff_add_eq' ,movement (w i) h.1,angle h (g.pos i)]

theorem sites (w : ∀ i, Station (X i) (s i)) :
    ∀ᶠ i in ℱ, ∀ u : ℝ, Local.UpperSite22 (X i) (refAt c X i)
      (sweep (X i) (s i) (clock (X i) (c i) u)) := by
  apply Contact.throughout (fun _ => 0)
  intro u
  have d := target g (fun i => (w i).view) u g.side4
  have e := target g (fun i => (w i).view) u g.side22
  rw [Secant.at_four g.box] at d
  rw [Secant.stage_end22] at e
  filter_upwards [Swivel.sites d e c] with i k
  apply k
  have n : (X i).specimen.index .B ≠ (X i).specimen.index .V := by
    simp [Realize.Data.index]
  exact (show sweep (X i) (s i) (clock (X i) (c i) (u i)) ((X i).specimen.index .B) =
    s i ((X i).specimen.index .B) from ite_eq_right n).trans (w i).top
end Vertical
end
end Bloom.Plan.MeshCert.Accuracy

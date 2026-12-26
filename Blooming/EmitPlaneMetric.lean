import Blooming.PanelTipRead
import Blooming.EmitPlaneAlong
import Blooming.EmitPlaneSecant
import Blooming.EmitPlaneRay
import Blooming.PanelTipRates
import Blooming.EmitPlaneFour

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
open Cert.Ref.Tangent (Y L m baseB tip E0 D4 trim)
namespace Secant

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sensor_one : 1 < Trial.sensor truth (pt truth Forge.eOne) := by
  have b := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=Cert.V.dot Y Forge.eOne-1) (by decide +kernel)
  change 0 < Trial.sensor truth (pt truth Forge.eOne) - ((1:ℤ):ℝ) at b
  rwa [Int.cast_one,sub_pos] at b

open Trend (stage)

def end22 : Cert.Ref.Pt :=
  Forge.eOne - Cert.V.scale (Cert.V.dot Cert.Ref.Tangent.normal E0 /
    Cert.V.dot Cert.Ref.Tangent.normal (D4-E0)) (tip-Forge.eOne)

theorem stage_end22 : stage truth (pt truth (trim D4)) = pt truth end22 := by
  rw [at_trim Reference.at_root.1,end22,Cert.Ref.Panel.sub_pt,
    Cert.Ref.Panel.scale_pt,Cert.Ref.Panel.sub_pt]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sensor_22 : 1 < Trial.sensor truth (stage truth (pt truth (trim D4))) := by
  rw [stage_end22]
  have b := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=Cert.V.dot Y end22-1) (by decide +kernel)
  change 0 < Trial.sensor truth (pt truth end22) - ((1:ℤ):ℝ) at b
  rwa [Int.cast_one,sub_pos] at b

theorem secant_nonzero :
    Trial.sensor truth (stage truth (pt truth (trim D4))) -
      Trial.sensor truth (stage truth (pt truth D4)) ≠ 0 := by
  have b := Reference.at_root
  have u : Trial.sensor truth (pt truth tip) = 0 := b.2.1
  rw [at_four b.1,at_trim b.1,change_sensor,u]
  convert mul_ne_zero cut_ne (zero_lt_one.trans sensor_one).ne' using 1
  ring
end Secant

variable {b : α → ℝ} {P : α → V} {p : V}
theorem Close.sensor (h : Close ℱ b P (fun _ => p) p) (a : α → PhysicalTest.Point) :
    Near ℱ b (fun i => Trial.sensor (a i) (P i)) (fun _ => Trial.sensor truth p)
      (Trial.sensor truth p) := by
  exact ((Close.const ℱ b (pt truth Y)).dot h).change
    (fun i => Trend.same_q truth (a i) _) (fun _ => rfl) rfl

theorem Close.edge (h : Close ℱ b P (fun _ => p) p) (a : α → PhysicalTest.Point) :
    Near ℱ b (fun i => Trial.edge (a i) (P i)) (fun _ => Trial.edge truth p)
      (Trial.edge truth p) := by
  have d := (Close.const ℱ b (pt truth L)).dot h
  have r := (Near.const ℱ b (eval truth m)).mul ((Close.const ℱ b (pt truth Cert.Ref.F)).dot h)
  have z := Near.const ℱ b (Spatial.dot (pt truth L) (pt truth baseB) -
    eval truth m * Spatial.dot (pt truth Cert.Ref.F) (pt truth baseB))
  exact ((d.sub r).sub z).change (fun i => Trend.same_g truth (a i) _) (fun _ => rfl) rfl

namespace Trend
variable (g : Trend ℱ c X truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}
def Placed (ℱ : Filter α) (c : α → ℚ) (X : α → Sample)
    (s : ∀ i, Fin (dim (X i)) → Time) :=
  ∀ {P Q : α → V} {p : V}, Close ℱ (precision X) P Q p →
    Close ℱ (precision X)
      (fun i => (body (X i)).world (s i) (origin (X i).input) (P i))
      (fun i => stage (refAt c X i) (Q i)) (stage truth p)

include g

theorem travel_point (a : Placed ℱ c X s) {k : Nat} {p : V}
    (u : Close ℱ (shift X) (fun i => (X i).ptAt k) (fun _ => p) p) :
    Close ℱ (shift X) (fun i => viewed (X i) (s i) k)
      (fun _ => stage truth p) (stage truth p) := by
  have b := a (Close.same (precision X) u.left)
  exact (g.shadow s u.left b.left).trans (b.aspect.trans (g.rotated u))

theorem slope_accuracy {D : α → ℝ} (a : Near ℱ (shift X) D (fun _ => eval truth Forge.cZero)
    (eval truth Forge.cZero)) :
    ∀ᶠ i in ℱ, ∀ f : Fine (c i) (allowance (c i)),
      |D i - (rates f.pos (X i).input).c₀| ≤
        allowance (c i) * Scale.nu (cap (X i).input) (τ (c i) (X i).input) := by
  filter_upwards [aspect_error g (a.trans (g.measured_constant Forge.cZero_ok).aspect.symm) zero_lt_one] with i t f
  rw [div_one] at t
  exact t

theorem tilt_error (w : Placed ℱ c X s) :
    ∀ᶠ i in ℱ, ∀ f : Fine (c i) (allowance (c i)),
      |Local.tilt22 (X i) (refAt c X i) (s i) - (rates f.pos (X i).input).c₀| ≤
        allowance (c i) * Scale.nu (cap (X i).input) (τ (c i) (X i).input) := by
  have d := g.travel_point w (k:=22) g.side22
  have r := (d.edge (refAt c X)).neg.div (d.sensor (refAt c X))
    (zero_lt_one.trans Secant.sensor_22).ne'
  have t : -Trial.edge truth (stage truth (pt truth (trim D4))) /
      Trial.sensor truth (stage truth (pt truth (trim D4))) = eval truth Forge.cZero := by
    have d := Secant.exact_slope
    have a : Trial.sensor truth (pt truth tip) = 0 := Reference.at_root.2.1
    have b : Trial.edge truth (pt truth tip) = 0 := Reference.at_root.2.2.1
    rwa [Secant.at_four g.box,a,b,sub_zero,sub_zero] at d
  exact g.slope_accuracy (D:=fun i => Local.tilt22 (X i) (refAt c X i) (s i))
    (r.change (fun _ => rfl) (fun _ => t) t)
end Trend
end
end Bloom.Plan.MeshCert.Accuracy

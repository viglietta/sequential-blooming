import Blooming.AngularSmallSenseBand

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

namespace Trend
open Dock
open Swivel (pole)
variable (g : Trend ℱ c X truth)
include g

theorem approach22 (w : ∀ i, Working (X i) (s i)) :
    ∀ᶠ i in ℱ, ∀ _f : Angular.Sense.Fine (c i) (allowance (c i)), ∀ d : ℝ, 0 ≤ d →
      let n := moveAxis (X i) (s i) (Accuracy.wallNormal (X i))
      let a := ptA (X i) (s i) 22 - Swivel.head (X i)
      Release.delta (-d) (dot (cross pole n) a) (dot (cross pole (cross pole n)) a)
        ≤ Scale.eps (τ (c i) (X i).input) * Scale.leftDrop (register (X i).input) +
          Scale.eps (τ (c i) (X i).input) / 100 := by
  have j := (g.window (fun i => (w i).viewing) (fun i => (w i).base)).1
  have n := j.transport g g.wallNormal.left j.normal
  have p := (j.spot g g.side22).sub (Swivel.jointC g).aspect
  have r : Close ℱ (shift X) (fun i => ptA (X i) (s i) 22 - Swivel.head (X i))
      (fun _ => pt truth (Tangent.trim Tangent.D4)) (pt truth (Tangent.trim Tangent.D4)) :=
    p.change (fun _ => rfl) (fun _ => sub_zero _) (sub_zero _)
  let a := Close.const ℱ (shift X) pole
  have gain := ((n.dot r).sub ((a.dot n).mul (a.dot r))).trans
    (g.measured_constant Forge.accel_ok).aspect.symm
  have slope := aspect_error g gain (by norm_num : (0:ℝ)<1)
  have t := g.backing (fun i => (w i).base) g.corner22.left
  have l := (t.trans g.corner22).sub (Swivel.jointC g)
  have y := (((Close.const ℱ (bandAt c X) pole).cross (g.swivel_axis w)).dot (l.relax g)).neg
  have velocity := g.band_error y
  filter_upwards [slope,velocity] with i u q f d _
  rw [div_one] at u
  apply entry_envelope f u
  apply Trial.derivative_data f (g.lim i)
  unfold Trial.derivative
  rw [axle_at]
  rw [sub_zero] at q
  exact q

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

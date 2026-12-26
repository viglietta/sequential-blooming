import Blooming.AngularSmallSenseBendRate
import Blooming.EmitPlaneDisplacement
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
open Swivel (pole)

private theorem peak {a b d u : ℝ} (h : 0 < u) (p : u^2 = 2*a*u + b^2) :
    Release.delta (-d) (-b) (-a) ≤ b^2/u := by
  unfold Release.delta
  rw [neg_sq,div_le_div_iff₀ (by positivity) h]
  linarith only [sq_nonneg (d*u-b),congrArg (fun x : ℝ => d^2*x) p]

theorem swing_envelope {n a : V} (d : ℝ) (p : 0 < accelAt pole n a) :
    Release.delta (-d) (dot (cross pole n) a) (dot (cross pole (cross pole n)) a)
      ≤ drop (accelAt pole n a) (rateAt pole n a) := by
  have m := peak (d:=d) (a:=accelAt pole n a) (b:=rateAt pole n a)
    (u:=accelAt pole n a + Real.sqrt ((accelAt pole n a)^2+(rateAt pole n a)^2))
    (by positivity) (by linarith only [Real.sq_sqrt (show 0 ≤ (accelAt pole n a)^2+(rateAt pole n a)^2 by positivity)])
  have t : dot (cross pole (cross pole n)) a = -accelAt pole n a := by
    rw [cross_sq,Swivel.unit,one_smul,dot_swap,dot_minus,dot_right,dot_swap a pole,dot_swap a n]
    unfold accelAt
    ring
  rw [t]
  rw [rateAt,neg_neg] at m
  exact m

theorem entry_envelope {z : ℚ} {v : Compact.Emit.Fixed} {n a : V}
    (f : Angular.Sense.Fine z (allowance z))
    (h : |accelAt pole n a - acceleration z v| ≤ allowance z * Scale.nu (cap v) (τ z v))
    (g : |rateAt pole n a - Forge.velocity z v| ≤ allowance z * travel z v) (d : ℝ) :
    Release.delta (-d) (dot (cross pole n) a) (dot (cross pole (cross pole n)) a)
      ≤ Scale.eps (τ z v) * Scale.leftDrop (register v) + Scale.eps (τ z v) / 100 := by
  have p : 0 < accelAt pole n a := by linarith only [abs_le.mp h,f.capped v,(accel_fit z v).1]
  apply (swing_envelope d p).trans
  have u := entry_drop f v h g
  have q : 0 < Scale.eps (τ z v) := pow_pos (f.tiny _).pos 4
  linarith only [abs_le.mp u,f.tight v,q]

end Dock
end
end Bloom.Plan.MeshCert.Accuracy

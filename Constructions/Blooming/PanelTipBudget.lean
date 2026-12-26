import Blooming.PanelTipRead
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Realize Target
open Cert.Ref.Panel (pt U)
open Cert.Ref (bounds)
open Pattern
namespace Trend
variable (g : Trend ℱ c X v)

open Trace (Flag)
open Angular.Fan (transport_sub transport_smul)

open Angular.Sense.Local
variable {s : ∀ i, Fin (dim (X i)) → Time}

open Cert.Ref
theorem move_g (a : PhysicalTest.Point) (p : Spatial.V) (t : ℝ) :
    Trial.edge a (p + t • pt a Tangent.normal) =
    Trial.edge a p + Panel.eval a Forge.kD * t := by
  have z : Panel.eval a Forge.kD = dot (pt a Tangent.L) (pt a Tangent.normal) -
      Panel.eval a Tangent.m * dot (pt a F) (pt a Tangent.normal) := rfl
  simp only [Trial.edge,dot_plus,dot_right,z]
  ring

theorem move_q (a : PhysicalTest.Point) (p : Spatial.V) (t : ℝ) :
    Trial.sensor a (p + t • pt a Tangent.normal) =
    Trial.sensor a p + Trial.sensor a (pt a Tangent.normal) * t := by
  rw [Trial.sensor,dot_plus,dot_right,mul_comm t]; rfl

theorem budget {u p t d a m f : ℝ} (k : |u - (p + d*t)| ≤ f/100)
    (j : |(m*d-a)*t| ≤ f/100) (h : |m| ≤ 5) :
    |m*u - (m*p + a*t)| ≤ f/4 := by
  have b := mul_le_mul h k (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at b
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp b,abs_le.mp j,(abs_nonneg _).trans j]

theorem edge_budget {u p t d a f : ℝ} (k : |u - (p + d*t)| ≤ f/100)
    (j : |(d-a)*t| ≤ f/100) :
    |u - (p + a*t)| ≤ f/4 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp k,abs_le.mp j,(abs_nonneg _).trans j]

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

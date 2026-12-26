import Blooming.PanelPivotR
import Blooming.PanelSeam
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

def seam (p : PhysicalTest.Point) :=
    cotan (smallTurn p) • U p .c - cross (U p .c) (arm p)

theorem unit_seam {p : PhysicalTest.Point} (h : Cert.Brackets bounds p) :
    0 < Spatial.sq (seam p) ∧ dir (seam p) = middle p := by
  rw [seam,Realize.interface h]
  apply scaled _ (middle_one h)
  have := (bounds24 h).1
  unfold csc
  positivity

theorem levelQ (x : Sample) : level x .Q = 0 := by
  rw [rowLevel,show rowD x .Q = 0 by change ((0:ℚ):ℝ) = 0;norm_num,mul_zero]

theorem rowV (x : Sample) : rowN x .V =
    (x.seed.cot:ℝ) • x.axes.S - x.axes.D - (x.seed.taper:ℝ) • x.axes.R := by
  rw [rowN,Seed.row,Seed.gate,transport_sub,transport_sub,transport_smul,transport_smul];rfl

theorem levelV (x : Sample) : rowD x .V = -750*(x.seed.taper:ℝ) := by
  change (((-750*x.seed.taper):ℚ):ℝ) = _
  push_cast; rfl

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

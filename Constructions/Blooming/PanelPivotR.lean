import Blooming.PanelRawRow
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

open Blend

theorem unit_mix {p : PhysicalTest.Point} (h : Cert.Brackets bounds p) :
    0 < Spatial.sq (Past.mix p (fraction (p .y))) ∧
    dir (Past.mix p (fraction (p .y))) = U p .P := by
  have s : Spatial.sq (U p .P) = 1 := by
    rw [Cert.Ref.Panel.parentC]
    exact (Spatial.norm (cayley ..)).trans (Cert.Ref.Panel.unitC p)
  rw [(Blend.identity h).2]
  exact scaled (Blend.identity h).1 s

theorem planeC (x : Sample) (p : PhysicalTest.Point) : x.specimen.plane (some .C) = U p .C := by
  rw [rowPlane,(Angular.Fan.Round.start p).2.2];rfl

theorem levelC (x : Sample) : level x .C = 0 := by
  rw [rowLevel,show rowD x .C = 0 by change ((0:ℚ):ℝ) = 0;norm_num,mul_zero]

theorem fixedC :
    Close ℱ (precision X) (fun i => (X i).specimen.plane (some .C))
      (fun i => U (refAt c X i) .C) (U v .C) ∧
    Near ℱ (precision X) (fun i => level (X i) .C) (fun _ => 0) 0 := by
  refine ⟨(Close.const ℱ _ (U v .C)).change (fun i => (planeC (X i) v).symm) ?_ rfl,
    (Near.const ℱ _ 0).change (fun i => (levelC _).symm) (fun _ => rfl) rfl⟩
  intro i;rw [←planeC (X i),←planeC (X i)]

include g
theorem fixedR :
    Close ℱ (precision X) (fun i => (X i).specimen.plane (some .R))
      (fun i => U (refAt c X i) .P) (U v .P) ∧
    Near ℱ (precision X) (fun i => level (X i) .R) (fun _ => 0) 0 := by
  have m := g.weightR
  have a := (Near.const _ _ 1).sub m
  have b := (g.axis_C.smul m).add ((Close.const _ _ ((0,-1,0):V)).smul a)
  refine rows (F:=fun i => Past.mix (refAt c X i) (fraction (refAt c X i .y)))
    (U:=Past.mix v (fraction (v .y))) (b.change ?_ (fun _ => rfl) rfl) ?_
      (unit_mix g.box).1 (fun i => (unit_mix (within i)).2) (unit_mix g.box).2
  · intro i
    exact (Past.atMix (j:=.R) (.inr rfl) (X i)).1.symm
  refine ((g.eta_close.neg.mul m).mul a).change ?_ (fun _ => by simp) (by simp)
  intro i
  exact (Past.atMix (j:=.R) (.inr rfl) (X i)).2.symm

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

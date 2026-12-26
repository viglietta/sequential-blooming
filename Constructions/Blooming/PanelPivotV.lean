import Blooming.PanelCotan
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

include g
theorem fixedV :
    Close ℱ (precision X) (fun i => (X i).specimen.plane (some .V))
      (fun i => middle (refAt c X i)) (middle v) ∧
    Near ℱ (precision X) (fun i => level (X i) .V) (fun _ => 0) 0 := by
  have b := ((g.axis_S.smul g.cot_close).sub g.axis_D).sub (g.axis_R.zero_smul g.taper_close)
  refine rows (F:=fun i => seam (refAt c X i)) (U:=seam v)
    (b.change (fun i => (rowV _).symm) (fun _ => sub_zero _) (sub_zero _)) ?_
      (unit_seam g.box).1 (fun i => (unit_seam (within i)).2) (unit_seam g.box).2
  exact ((Near.const _ _ (-750)).mul g.taper_close).change (fun i => (levelV _).symm)
    (fun _ => mul_zero _) (mul_zero _)

omit g in
theorem rowQ (x : Sample) : dir x.axes.S = x.specimen.plane (some .Q) :=
  (rowPlane x .Q).symm

theorem fixedQ :
    Close ℱ (precision X) (fun i => (X i).specimen.plane (some .Q))
      (fun i => U (refAt c X i) .c) (U v .c) ∧
    Near ℱ (precision X) (fun i => level (X i) .Q) (fun _ => 0) 0 := by
  have a := (child_one g.box)
  refine ⟨(g.axis_S.unit (a.symm ▸ (zero_lt_one : (0:ℝ) < 1))).change
    (fun i => rowQ (X i)) (fun i => unit_dir (child_one (within i)))
    (unit_dir a), (Near.const ℱ _ 0).change (fun i => (levelQ (X i)).symm)
    (fun _ => rfl) rfl⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.AngularSmallSenseBill
import Blooming.PanelRules
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local
open Past (A₀ s₀)
open Trace (Flag)

theorem guideG (x : Sample) :
    x.specimen.body.plane (x.specimen.face .G) = dir (A₀ + x.t^6 • s₀) := by
  change x.valid.signs.body.plane (number (Pattern.label .G)) = _
  rw [x.valid.signs.plane_eq,Raw.plane]
  congr 1
  change real (EmitPlane.Support.thinG x.seed.η).1 = _
  ext <;> norm_num [EmitPlane.Support.thinG,EmitPlane.Support.roof,EmitPlane.Support.fixedC,
    real,Seed.η,Seed.κ,A₀,s₀,Past.C₀,Sample.t] <;> ring

theorem guideA (x : Sample) :
    x.specimen.body.plane (x.specimen.body.tree.parent (x.specimen.index .G)) = dir A₀ := by
  rw [x.specimen.table.fixed,Data.index,tree_parent]
  change x.valid.signs.body.plane (number (Pattern.label .A)) = _
  rw [x.valid.signs.plane_eq,Raw.plane]
  change dir (real EmitPlane.Support.roof.1) = _
  rw [show real EmitPlane.Support.roof.1 = (2:ℝ) • A₀ by
      norm_num [real,EmitPlane.Support.roof,A₀],dir_scale (by norm_num)]

def pivotG (x : Sample) := (x.specimen.body.hinge (x.specimen.index .G)).w

private theorem own (x : V) : vector x x = 0 := by
  unfold vector
  have y : cross x x = 0 := by ext <;> simp [cross] <;> ring
  rw [y,smul_zero]

theorem Trend.guide (h : Trend ℱ c X v) :
    Close ℱ (precision X) (fun i => pivotG (X i)) (fun _ => 0) 0 := by
  have z : Tendsto (precision X) ℱ (𝓝 0) := by
    have g := h.past.time.pow 6
    rw [zero_pow (by decide : 6 ≠ 0)] at g
    exact g
  have a := Close.const ℱ (precision X) A₀
  have k := a.add ((Close.const ℱ (precision X) s₀).zero_smul (Near.zero _ z))
  simp only [add_zero] at k
  have w : 0 < Spatial.sq A₀ := by norm_num [Spatial.sq,dot,A₀]
  have u : 1 + dot (dir A₀) (dir A₀) ≠ 0 := by
    change 1 + Spatial.sq (dir A₀) ≠ 0
    exact (add_pos_of_pos_of_nonneg one_pos (nonneg _)).ne'
  have r := (k.unit w).rotation (a.unit w) u
  apply r.change
  · intro i
    change _ = vector ((X i).specimen.body.plane ((X i).specimen.face .G))
      ((X i).specimen.body.plane ((X i).specimen.body.tree.parent ((X i).specimen.index .G)))
    rw [guideG,guideA]
  · intro i;exact own _
  exact own _

end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.PanelWeight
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

def rowN (x : Sample) (j : Flag) := real (x.seed.row j).1
def rowD (x : Sample) (j : Flag) := ((x.seed.row j).2:ℝ)
def level (x : Sample) (j : Flag) := x.specimen.body.offset (x.specimen.face j)

theorem rowPlane (x : Sample) (j : Flag) : x.specimen.plane (some j) = dir (rowN x j) := by
  change x.valid.signs.body.plane (number (Pattern.label j)) = _
  rw [x.valid.signs.plane_eq];rfl

theorem rowLevel (x : Sample) (j : Flag) :
    level x j = 1 / mag (rowN x j) * rowD x j := by
  change x.valid.signs.body.offset (number (Pattern.label j)) = _
  rw [x.valid.signs.offset_eq];rfl

theorem rows {j : Flag} {F P : α → V} {U W : V}
    (h : Close ℱ (precision X) (fun i => rowN (X i) j) F U)
    (p : Near ℱ (precision X) (fun i => rowD (X i) j) (fun _ => 0) 0)
    (nz : 0 < Spatial.sq U) (q : ∀ i, dir (F i) = P i) (t : dir U = W) :
    Close ℱ (precision X) (fun i => (X i).specimen.plane (some j)) P W ∧
    Near ℱ (precision X) (fun i => level (X i) j) (fun _ => 0) 0 := by
  refine ⟨(h.unit nz).change (fun i => (rowPlane (X i) j).symm) q t,?_⟩
  exact (((Near.const _ _ 1).div (h.norm nz) (mag_pos nz).ne').mul p).change
    (fun i => (rowLevel (X i) j).symm) (fun _ => mul_zero _) (mul_zero _)

theorem scaled {p : V} {a : ℝ} (e : 0 < a) (h : Spatial.sq p = 1) :
    0 < Spatial.sq (a • p) ∧ dir (a • p) = p := by
  refine ⟨(Spatial.nonneg _).lt_of_ne ?_,by rw [dir_scale e,unit_dir h]⟩
  intro w
  have r : p ≠ 0 := by intro z; simp [z,Spatial.sq,dot] at h
  exact smul_ne_zero e.ne' r (Spatial.sq_zero w.symm)

include g
theorem eta_close : Near ℱ (precision X) (fun i => ((X i).seed.η:ℝ)) (fun _ => 0) 0 := by
  refine ⟨g.past.eta,tendsto_const_nhds,1,zero_le_one,Eventually.of_forall fun i => ?_⟩
  rw [sub_zero,one_mul,show ((X i).seed.η:ℝ) = precision X i by
    simp [precision,Sample.t,Seed.η,Seed.κ];ring]

theorem taper_close : Near ℱ (precision X) (fun i => ((X i).seed.taper:ℝ)) (fun _ => 0) 0 :=
  (g.eta_close.mul (Near.same _ g.past.csc)).change
    (fun _ => by simp [Seed.taper]) (fun _ => zero_mul _) (zero_mul _)

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

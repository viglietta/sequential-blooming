import Blooming.PanelErrorVec
import Blooming.EmitPlaneLift
import Blooming.AngularSmallSenseResidual
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

structure Trend (ℱ : Filter α) (c : α → ℚ) (X : α → Sample) (v : PhysicalTest.Point) : Prop where
  eq : ∀ i, (X i).seed = Forge.output (c i) (X i).input
  pos : ∀ i, 0 < c i
  lim : ∀ i, c i ≤ Forge.limit
  tend : Tendsto (fun i => (c i:ℝ)) ℱ (𝓝 0)
  box : Cert.Brackets Cert.Ref.bounds v
  root : ∀ j, Tendsto (fun i => Trial.base (c i) (X i).input j) ℱ (𝓝 (v j))
  past : Past.Limits ℱ X v

abbrev precision (X : α → Sample) := fun i => (X i).t^6
def allowance (c : ℚ) := 1 / Real.sqrt (c:ℝ)
variable (g : Trend ℱ c X v)
include g

theorem Trend.allow : Tendsto (fun i => allowance (c i)) ℱ atTop := by
  have h := g.tend.sqrt
  rw [Real.sqrt_zero] at h
  have n : Tendsto (fun i => Real.sqrt (c i:ℝ)) ℱ (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun i => Real.sqrt_pos.mpr
      (by exact_mod_cast g.pos i)⟩
  simp only [allowance,one_div]
  exact n.inv_tendsto_nhdsGT_zero

theorem Trend.fine : ∀ᶠ i in ℱ, Fine (c i) (allowance (c i)) := by
  have h := g.tend.sqrt
  rw [Real.sqrt_zero] at h
  filter_upwards [g.allow.eventually (eventually_ge_atTop 1),
    h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/1000000))] with i m n
  refine ⟨g.pos i,m,?_⟩
  have p : 0 < (c i:ℝ) := by exact_mod_cast g.pos i
  unfold allowance
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (Real.sqrt_pos.mpr p)]
  exact (Real.mul_self_sqrt p.le).symm.le.trans
    (mul_le_mul_of_nonneg_right n (Real.sqrt_nonneg _))

end
end Bloom.Plan.MeshCert.Accuracy

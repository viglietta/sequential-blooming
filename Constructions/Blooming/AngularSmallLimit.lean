import Blooming.AngularSmallTail

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan
noncomputable section
variable {n : Nat} {r : Raw n} {f : Mesh.Frame n} {κ : ℝ}

open Filter Topology
variable {α : Type} {ℱ : Filter α} {F : α → Realize.Data} {t : α → ℝ} {R : ℝ}

theorem vanishes (limit : Tendsto t ℱ (𝓝 0))
    (panels : ∀ᶠ x in ℱ, ∃ n : Nat, ∃ r : Raw n, ∃ s : r.Signs,
      ∃ f : Mesh.Frame n, ∃ a : Axes, ∃ δ, F x = data s ∧
        Matches a r f (Scale.kappa (t x)) ∧ f.Small δ (Scale.kappa (t x)) ∧ Pins s R) :
    Tendsto (fun x => budget (F x).body (F x).tail) ℱ (𝓝 0) := by
  have y : Tendsto (fun x => Scale.kappa (t x)) ℱ (𝓝 0) := by
    simpa [Scale.kappa] using limit.pow 3
  have u : Tendsto (fun x => 18 * Scale.kappa (t x) * (1+R)) ℱ (𝓝 0) := by
    simpa using (y.const_mul (18:ℝ)).mul_const (1+R)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun x => (F x).cost_nn) ?_
  filter_upwards [panels,y.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))]
    with x h k
  obtain ⟨n,r,s,f,a,δ,e,m,z,p⟩ := h
  rw [e]
  exact tail_cost s m z k.le p

end
end Bloom.Angular.Fan

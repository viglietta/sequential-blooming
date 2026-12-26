import Blooming.PanelScale
import Blooming.AngularSmallSeedEnd

namespace Bloom.Angular.Fan
open Spatial Pattern Plan Plan.EmitPlane Compact Compact.Emit Scale
noncomputable section
variable {v : Fixed} {b : Seed (Logic.N (register v))}

def Fine.gauge (i : Fine b) (w : Window b) : Gauge w.axes where
  c := w.chart
  R := mag w.axes.R
  D := mag w.axes.D
  S := mag w.axes.S
  radial := w.readR
  depth := w.readD
  height := w.readS
  r := by linarith only [(i.bounds w).1]
  d := by linarith only [(i.bounds w).2.1]
  s := by linarith only [(i.bounds w).2.2.1]

namespace Profile
variable (p : Profile v b)
include p

theorem mass_bound : p.ordered.frame.mass ≤ kappa b.t/16384 := by
  let B : ℝ := MachineGraph.scaleBudget (register v)
  have big : 4 ≤ B := by
    unfold B
    rw [budget_formula]
    have c : (1:ℝ) ≤ ((Logic.N (register v):ℝ)+1)^5 := one_le_pow₀ (by simp)
    have e : (1:ℝ) ≤ (Logic.K (register v):ℝ)+1 := by simp
    linarith only [mul_le_mul c e zero_le_one (by positivity)]
  have t : B*(b.t:ℝ) ≤ 1/16384 := by
    have a := mul_le_mul_of_nonneg_right big (show 0 ≤ B*(b.t:ℝ) from
      mul_nonneg p.scale.budget.le p.scale.pos.le)
    have v : B^2*(b.t:ℝ) ≤ 1/4096 := p.scale.scale
    linarith only [a,v]
  have c : p.ordered.frame.mass ≤ sigma (weightTotal (register v)) b.t :=
    (Mesh.compare (v:=p.ordered.frame.β) p.widths _).trans (width_total _ _).le
  have y : sigma (weightTotal (register v)) b.t / kappa b.t ≤ B*(b.t:ℝ) :=
    (p.scale.spacing (Scale.ranges (register v)).2.1 (D:=B) le_rfl p.scale.budget.le).1
  exact c.trans (by linarith only [(div_le_iff₀ p.small.pos).mp (y.trans t)])

theorem cap_budget : kappa b.t ≤ 1/16384 := by
  have q := pow_le_pow_left₀ p.scale.pos.le p.scale.tiny 3
  exact q.trans (by norm_num)
end Profile

end
end Bloom.Angular.Fan

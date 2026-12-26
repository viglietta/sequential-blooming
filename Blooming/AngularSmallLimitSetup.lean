import Blooming.AngularSmallRoundBounds
import Blooming.AngularSmallLimitSeam

namespace Bloom.Plan.EmitPlane.Instrument
open Compact.Emit Angular.Fan Angular.Fan.Round Realize Filter Topology
noncomputable section
variable {α : Type} {ℱ : Filter α} {v : Cert.Ref.Tangent.Point}
    {c : α → ℚ} {d : α → Setup} {h : α → ℚ} {a : α → Fixed}

theorem step_limit (a : α → Fixed) (pos : ∀ᶠ i in ℱ, 0 < c i)
    (sc : Tendsto (fun i => (c i:ℝ)) ℱ (𝓝 0)) :
    Tendsto (fun i => (step (c i) (a i):ℝ)) ℱ (𝓝 0) := by
  have z := sc.eventually (gt_mem_nhds zero_lt_one)
  have l : ∀ᶠ i in ℱ, 0 ≤ (step (c i) (a i):ℝ) ∧ (step (c i) (a i):ℝ) ≤ c i := by
    filter_upwards [pos,z] with i u b
    have m := small u (by exact_mod_cast b.le) (a i)
    exact ⟨m.pos.le,m.tiny⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sc
    (l.mono fun _ x => x.1) (l.mono fun _ x => x.2)

theorem precision_limit (pos : ∀ᶠ i in ℱ, 0 < c i)
    (sc : Tendsto (fun i => (step (c i) (a i):ℝ)) ℱ (𝓝 0)) :
    Tendsto (fun i => Scale.dyadic (digits (c i) (a i))) ℱ (𝓝 0) := by
  have y := sc.pow 6
  rw [zero_pow (by decide : 6 ≠ 0)] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y
    (Eventually.of_forall fun i => (Scale.dyadic_pos _).le) ?_
  filter_upwards [pos] with i g
  exact (le_mul_of_one_le_left (Scale.dyadic_pos _).le (by norm_num)).trans
    (digits_bound g (a i))

theorem angle_box (box : Cert.Brackets Cert.Ref.bounds v)
    {t : ℝ} (e : |t - v .h| ≤ 1/1000) : Angle t := by
  have g := box Cert.Ref.Param.h
  norm_num [Cert.Ref.bounds,Cert.Ref.centerTick,Cert.Box.Holds,Cert.grid] at g
  rw [abs_le] at e
  unfold Angle
  constructor <;> linarith only [g,e]

theorem build_limit (box : Cert.Brackets Cert.Ref.bounds v)
    (pos : ∀ᶠ i in ℱ, 0 < c i)
    (sc : Tendsto (fun i => (step (c i) (a i):ℝ)) ℱ (𝓝 0))
    (u : Tendsto (fun i => ((d i).u:ℝ)) ℱ (𝓝 (v .u))) :
    Approach ℱ (fun i => build (c i) (a i) (d i)) v := by
  have z : ∀ᶠ i in ℱ, Near (d i).u := by
    filter_upwards [Metric.tendsto_nhds.mp u (1/10^8) (by norm_num)] with i e
    exact near (x:=v) box (by rw [Real.dist_eq] at e;exact e.le)
  exact approach (y:=fun i => raw (c i) (a i) (d i)) box u (precision_limit pos sc) z
    (Eventually.of_forall fun i => by unfold digits demand;omega)

theorem seam_limit (box : Cert.Brackets Cert.Ref.bounds v)
    (pos : ∀ᶠ i in ℱ, 0 < c i)
    (sc : Tendsto (fun i => (step (c i) (a i):ℝ)) ℱ (𝓝 0))
    (u : Tendsto (fun i => ((d i).u:ℝ)) ℱ (𝓝 (v .u)))
    (angle : Tendsto (fun i => (h i:ℝ)) ℱ (𝓝 (v .h))) :
    let s := fun i => align (c i) (a i) (d i) (h i)
    Tendsto (fun i => ((s i).cot:ℝ)) ℱ (𝓝 (cotan (smallTurn v))) ∧
    Tendsto (fun i => ((s i).csc:ℝ)) ℱ (𝓝 (Realize.csc (smallTurn v))) :=
  (build_limit (d:=d) box pos sc u).cot_limit box angle

end
end Bloom.Plan.EmitPlane.Instrument

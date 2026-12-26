import Blooming.AngularSmallMixCoefficients

namespace Bloom.Plan.EmitPlane.Instrument.Blend
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {c : ℚ} {v : Fixed} {p : Nat} {y z : ℚ}

def Band (t : ℝ) := 4/100 ≤ t ∧ t ≤ 41/1000

theorem Band.good {t : ℝ} (h : Band t) : Good t := by
  constructor <;> linarith only [h.1,h.2]

theorem band {x : Cert.Ref.Tangent.Point} (a : Cert.Brackets Cert.Ref.bounds x)
    {t : ℝ} (e : |t - x .y| ≤ 1/100000) : Band t := by
  have g := a Cert.Ref.Param.y
  norm_num [Cert.Ref.bounds,Cert.Ref.centerTick,Cert.Box.Holds,Cert.grid] at g
  rw [abs_le] at e
  unfold Band
  constructor <;> linarith only [g,e]

theorem turn_bounds (pos : 0 < c) (lim : c ≤ 1/4096) (v : Fixed) :
    0 < (turnBy c v:ℝ) ∧ (turnBy c v:ℝ) ≤ (step c v:ℝ) := by
  let d := register v
  have t := small pos (lim.trans (by norm_num)) v
  have m := M_pos v
  have a : (Logic.M d:ℝ) ≤ MachineGraph.scaleBudget d := by
    linarith only [(Scale.ranges d).2.2.2.2,Nat.cast_nonneg (α:=ℝ) (Logic.K d)]
  have h := (mul_le_mul_of_nonneg_right a t.pos.le).trans (t.Bt.trans t.unit)
  have r := mul_le_mul_of_nonneg_right h (pow_nonneg t.pos.le 3)
  have k : (step c v:ℝ)^3 ≤ step c v := by
    simpa using pow_le_pow_of_le_one t.pos.le (t.tiny.trans t.unit) (by decide : 1 ≤ 3)
  unfold turnBy
  push_cast
  have w := t.pos
  constructor
  · positivity
  · unfold d at r
    linarith only [k,r,w]

theorem shift (pos : 0 < c) (lim : c ≤ 1/4096) (v : Fixed) (h : Band y) :
    (y:ℝ) < add y (turnBy c v) ∧ Good (add y (turnBy c v)) := by
  have b := turn_bounds pos lim v
  have s : (turnBy c v:ℝ) ≤ 1/4096 :=
    b.2.trans ((small pos (lim.trans (by norm_num)) v).tiny.trans
      (by simpa using (Rat.cast_le (K:=ℝ)).mpr lim))
  have w := between (by norm_num) (by norm_num) (show 4/100 ≤ (y:ℝ) ∧ (y:ℝ) ≤ 41/1000 from h)
    (show 0 ≤ (turnBy c v:ℝ) ∧ (turnBy c v:ℝ) ≤ 1/4096 from ⟨b.1.le,s⟩)
  have z : 0 < 1 - (y:ℝ)*turnBy c v := by linarith only [w]
  unfold Good add
  push_cast
  rw [lt_div_iff₀ z,le_div_iff₀ z,div_le_iff₀ z]
  refine ⟨?_,?_,?_⟩
  · linarith only [b.1,mul_nonneg (sq_nonneg (y:ℝ)) b.1.le]
  all_goals linarith only [w,b.1,s,h.1,h.2]

theorem decreasing (g : 60 ≤ p) (u : Good y) (v : Good z) (h : (y:ℝ) < z) :
    j p z < j p y := by
  have a : 0 < (A p y:ℝ) + 2*y := by linarith only [coeff g u,u.1]
  have b : 0 < (A p z:ℝ) + 2*z := by linarith only [coeff g v,v.1]
  have c : 0 < (parentMag p:ℝ) := by linarith only [parent p g]
  have k : 0 < (axisMag p:ℝ) := by linarith only [axis p g]
  have y₀ : 0 < (y:ℝ) := by linarith only [u.1]
  have z₀ := y₀.trans h
  have t : 0 < (parentMag p:ℝ)*axisMag p*((z:ℝ)-y)*(1+(y:ℝ)*z) := by
    have := sub_pos.mpr h
    positivity
  apply (Rat.cast_lt (K:=ℝ)).mp
  unfold j
  push_cast
  rw [div_lt_div_iff₀ b a]
  unfold A
  push_cast
  linarith only [t]

theorem order (pos : 0 < c) (lim : c ≤ 1/4096) (v : Fixed) (h : Band y) :
    l c v y < r c v y :=
  decreasing (by unfold digits demand;omega) h.good (shift pos lim v h).2
    (shift pos lim v h).1

end
end Bloom.Plan.EmitPlane.Instrument.Blend

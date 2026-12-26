import Blooming.PanelTrend

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Angular.Fan Angular.Fan.Round Angular.Sense
open Correct (Admissible Settings)
noncomputable section

variable {c : ℚ} (pos : 0 < c) (lim : c ≤ 1/4096)
include pos lim

theorem pay_nu (v : Fixed) :
    (step c v:ℝ)^4 * MachineGraph.scaleBudget (register v) ≤ Scale.nu (cap v) (step c v) := by
  have h := Instrument.small pos (lim.trans (by norm_num)) v
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.pos.le (h.tiny.trans h.unit)
    (by decide : 2 ≤ 4)) h.budget.le

theorem total_nu (v : Fixed) (f : Ridge → ℚ) (a : ℝ) (ha : 0 ≤ a)
    (u : ∀ z : Ridge, 0 < (z.mass:ℝ) → 16/100 < (z.slope:ℝ) ∧ (z.slope:ℝ) < 17/100 →
      788 < (z.start:ℝ) ∧ (z.start:ℝ) < 792 →
      0 ≤ (f z:ℝ) ∧ (f z:ℝ) ≤ a*(z.mass:ℝ)) :
    |(total c v f:ℝ)| ≤ a*Scale.nu (cap v) (step c v) := by
  have p := output_profile pos lim v
  have h (i : Fin (size v)) := u (row c v i) (p.ordered.mass i)
    (p.ordered.slope i) (p.ordered.origin i)
  have e : Mesh.sumTo (fun _ : Fin (size v) => (0:ℝ)) (size v) = 0 := by
    simpa only [zero_mul] using sum_scale (fun _ : Fin (size v) => (0:ℝ)) 0 (size v)
  have z := Mesh.compare (v:=fun _ => 0) (w:=fun i => (f (row c v i):ℝ))
    (fun i => (h i).1) (size v)
  rw [e] at z
  rw [total_eval,abs_of_nonneg z]
  refine (Mesh.compare (w:=fun i => a*(row c v i).mass) (fun i => (h i).2) _).trans ?_
  rw [sum_scale]
  apply mul_le_mul_of_nonneg_left _ ha
  have r : Mesh.sumTo (fun i => ((row c v i).mass:ℝ)) (size v) ≤
      Scale.sigma (Scale.weightTotal (register v)) (step c v) :=
    (Mesh.compare p.widths _).trans (width_total (register v) _).le
  apply r.trans
  exact (mul_le_mul_of_nonneg_left (Scale.ranges _).2.1
    (pow_nonneg (Instrument.small pos (lim.trans (by norm_num)) v).pos.le 4)).trans (pay_nu pos lim v)

theorem wall_nu (v : Fixed) :
    |(command c v .r:ℝ)| ≤ 2*Scale.nu (cap v) (step c v) ∧
    |(command c v .d:ℝ)| ≤ Scale.nu (cap v) (step c v) ∧
    |(command c v .offset:ℝ)| ≤ 1630*Scale.nu (cap v) (step c v) := by
  have h := Instrument.small pos (lim.trans (by norm_num)) v
  have k : (step c v:ℝ)^3 ≤ Scale.nu (cap v) (step c v) := by
    apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) h.big)
    exact pow_le_pow_of_le_one h.pos.le (h.tiny.trans h.unit) (by decide : 2 ≤ 3)
  have l := pow_nonneg h.pos.le 3
  have r := total_nu pos lim v (fun z => z.mass*z.slope) 1 zero_le_one
    (fun z m s b => by simpa using (coefficient z m s b).1)
  have d := total_nu pos lim v Ridge.mass 1 zero_le_one (fun z m _ _ => by simpa using m.le)
  have w := total_nu pos lim v (fun z => z.mass*z.start*z.slope) 800 (by norm_num)
    (fun z m s b => by simpa using (coefficient z m s b).2)
  simp only [command,Rat.cast_pow,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,
    Rat.cast_ofNat,abs_le] at r d w ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [r,d,w,l,k]

theorem magnitude_nu (v : Fixed) : |(gStar c v:ℝ)| ≤ Scale.nu (cap v) (step c v) ∧
    |(qStar c v:ℝ)| ≤ 4*Scale.nu (cap v) (step c v) := by
  have h := Instrument.small pos (lim.trans (by norm_num)) v
  obtain ⟨r,d,s,_⟩ := rounding c v
  obtain ⟨u,l,_⟩ := weights_bound v
  have a := mul_le_mul d u (abs_nonneg _) zero_le_one
  have b := mul_le_mul s l (abs_nonneg _) (by norm_num)
  have t := pow_nonneg h.pos.le 4
  have e := pay_nu pos lim v
  unfold gStar qStar
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_sub]
  constructor
  · rw [mul_assoc,abs_mul,abs_of_nonneg t,abs_mul]
    exact (mul_le_mul_of_nonneg_left a t).trans (by simpa using e)
  rw [abs_div,abs_mul,abs_of_nonneg t]
  apply (div_le_self (mul_nonneg t (abs_nonneg _)) (r.trans (le_abs_self _))).trans
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) t).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add b a) t,e]

theorem bound_nu (v : Fixed) (i : Correct.Knob) :
    |(command c v i:ℝ)| ≤ 2000*Scale.nu (cap v) (step c v) := by
  have h := Instrument.small pos (lim.trans (by norm_num)) v
  obtain ⟨a,b,d⟩ := wall_nu pos lim v
  have j : |(lowCap c v:ℝ)| ≤ Scale.nu (cap v) (step c v) := by
    unfold lowCap
    push_cast
    rw [abs_mul,abs_of_pos (pow_pos h.pos 4)]
    exact (mul_le_mul_of_nonneg_left (Blend.cap_budget v).1 (pow_nonneg h.pos.le 4)).trans
      (pay_nu pos lim v)
  have m := magnitude_nu pos lim v
  have w := speed pos lim v
  have n : 0 < Scale.nu (cap v) (step c v) := mul_pos h.budget (pow_pos h.pos 2)
  change 0 ≤ _ ∧ _ ≤ 24 * Scale.nu (cap v) (step c v) at w
  cases i
  · linarith only [a,n]
  · linarith only [b,n]
  · linarith only [d,n]
  all_goals rw [command]
  · linarith only [j,n]
  · linarith only [m,n]
  · linarith only [m,n]
  rw [abs_of_nonneg w.1]
  linarith only [w,n]

end
end Bloom.Plan.EmitPlane.Instrument.Forge

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
variable (g : Trend ℱ c X v)
include g

theorem Trend.step_eq (i : α) : (X i).t = (step (c i) (X i).input:ℝ) := by
  rw [Sample.t,g.eq i]
  rfl

theorem Trend.knob_near (j : Correct.Knob) :
    Near ℱ (fun i => Scale.nu (cap (X i).input) (X i).t)
      (fun i => (Forge.command (c i) (X i).input j:ℝ)) (fun _ => 0) 0 := by
  refine ⟨?_,tendsto_const_nhds,2000,by norm_num,Eventually.of_forall fun i => ?_⟩
  · have h := tendsto_const_nhds (x:=(2000:ℝ)) |>.mul (g.tend.pow 2)
    norm_num at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.neg) h
    all_goals
      intro i
      have k := (g.lim i).trans Forge.limit_le
      have l := Instrument.small (g.pos i) (k.trans (by norm_num)) (X i).input
      have e := abs_le.mp ((Forge.bound_nu (g.pos i) k (X i).input j).trans
        (mul_le_mul_of_nonneg_left l.nu_limit (by norm_num)))
      first | exact e.1 | exact e.2
  rw [g.step_eq,sub_zero]
  exact (Forge.bound_nu (g.pos i) ((g.lim i).trans Forge.limit_le) _ j).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end
end Bloom.Plan.MeshCert.Accuracy

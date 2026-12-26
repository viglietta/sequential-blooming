import Blooming.EmitPlaneAnglesRead
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

variable {c : ℚ} (pos : 0 < c) (lim : c ≤ limit)
include pos lim
theorem ratio_bound (v : Fixed) (f : Ridge → ℚ) (a : ℝ) (ha : 0 ≤ a)
    (u : ∀ z : Ridge, 0 < (z.mass:ℝ) → 16/100 < (z.slope:ℝ) ∧ (z.slope:ℝ) < 17/100 →
      788 < (z.start:ℝ) ∧ (z.start:ℝ) < 792 →
      0 ≤ (f z:ℝ) ∧ (f z:ℝ) ≤ a*(z.mass:ℝ)) :
    |(ratio c v f:ℝ)| ≤ a*c := by
  have t := Instrument.small pos (lim.trans (limit_le.trans (by norm_num))) v
  have p := output_profile pos (lim.trans limit_le) v
  have h (i : Fin (size v)) := u (row c v i) (p.ordered.mass i)
    (p.ordered.slope i) (p.ordered.origin i)
  have e : Mesh.sumTo (fun _ : Fin (size v) => (0:ℝ)) (size v) = 0 := by
    simpa only [zero_mul] using sum_scale (fun _ : Fin (size v) => (0:ℝ)) 0 (size v)
  have z := Mesh.compare (v:=fun _ => 0) (w:=fun i => (f (row c v i):ℝ))
    (fun i => (h i).1) (size v)
  rw [e] at z
  rw [ratio,Rat.cast_div,Rat.cast_pow,abs_div,abs_of_pos (pow_pos t.pos 3),
    div_le_iff₀ (pow_pos t.pos 3),total_eval,abs_of_nonneg z, mul_assoc]
  refine (Mesh.compare (w:=fun i => a*(row c v i).mass) (fun i => (h i).2) _).trans ?_
  rw [sum_scale]
  apply mul_le_mul_of_nonneg_left _ ha
  have r : Mesh.sumTo (fun i => ((row c v i).mass:ℝ)) (size v) ≤
      Scale.sigma (Scale.weightTotal (register v)) (step c v) :=
    (Mesh.compare p.widths _).trans (width_total (register v) _).le
  apply r.trans
  apply (mul_le_mul_of_nonneg_left (Scale.ranges _).2.1 (pow_nonneg t.pos.le 4)).trans
  linarith only [mul_le_mul_of_nonneg_right t.Bt (pow_nonneg t.pos.le 3)]

theorem ratios (v : Fixed) :
    |(ratio c v along:ℝ)| ≤ 1/10^25 ∧ |(ratio c v Ridge.mass:ℝ)| ≤ 1/10^25 ∧
    |(ratio c v level:ℝ)| ≤ 1/10^25 := by
  have a := ratio_bound pos lim v along 1 zero_le_one
    (fun z m s b => by simpa [along] using (coefficient z m s b).1)
  have d := ratio_bound pos lim v Ridge.mass 1 zero_le_one (fun z m _ _ => by simpa using m.le)
  have e := ratio_bound pos lim v level 800 (by norm_num)
    (fun z m s b => by simpa [level] using (coefficient z m s b).2)
  have h : (c:ℝ) ≤ (limit:ℝ) := by exact_mod_cast lim
  norm_num [limit] at h
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,d,e,h]

theorem angle_values (v : Fixed) :
    Fit .p (raw c v .p) ∧ Fit .r (raw c v .r) ∧
    Fit .cot (raw c v .cot) ∧ Fit .alpha (raw c v .alpha) := by
  have ct : (c:ℝ) ≤ (limit:ℝ) := by exact_mod_cast lim
  norm_num [limit] at ct
  have z := Blend.turn_bounds pos (lim.trans limit_le) v
  have m := (Instrument.small pos (lim.trans (limit_le.trans (by norm_num))) v).tiny
  have s : |(Blend.turnBy c v:ℝ)| ≤ 1/10^25 := by
    rw [abs_of_pos z.1]
    linarith only [m,z,ct]
  have e : 80 ≤ digits c v := by unfold digits demand;omega
  have g : Cert.Brackets angles (signals c v) := data_bound (agent_ok c v) e s
  obtain ⟨l,r,u,y⟩ := turn_fits g
  rw [read_eq] at u
  rw [alpha_eq] at y
  unfold signals at l r
  rw [blend_j _ _ _ _ _ (blend_shift ..)] at l
  rw [blend_j _ _ _ _ (agent c v .y) rfl] at r
  exact ⟨l,r,u,y⟩

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

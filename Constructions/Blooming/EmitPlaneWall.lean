import Blooming.EmitPlaneTotals

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

theorem coefficient (z : Ridge) (m : 0 < (z.mass:ℝ))
    (s : 16/100 < (z.slope:ℝ) ∧ (z.slope:ℝ) < 17/100)
    (b : 788 < (z.start:ℝ) ∧ (z.start:ℝ) < 792) :
    (0 ≤ (z.mass:ℝ)*z.slope ∧ (z.mass:ℝ)*z.slope ≤ z.mass) ∧
    (0 ≤ (z.mass:ℝ)*z.start*z.slope ∧ (z.mass:ℝ)*z.start*z.slope ≤ 800*z.mass) := by
  have p := mul_le_mul_of_nonneg_left
    (show (0:ℝ) ≤ z.slope by linarith only [s]) m.le
  have q := mul_le_mul_of_nonneg_left
    (show (z.slope:ℝ) ≤ 1 by linarith only [s]) m.le
  have r : 0 ≤ (z.start:ℝ) := by linarith only [b]
  have t := mul_le_mul_of_nonneg_right q r
  have u := mul_le_mul_of_nonneg_left b.2.le m.le
  refine ⟨⟨by linarith only [p],by linarith only [q]⟩,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right p r]
  linarith only [m,t,u]

theorem wall_bounds {c : ℚ} (pos : 0 < c) (lim : c ≤ 1/4096) (v : Fixed) :
    |(command c v .r:ℝ)| ≤ 2*(step c v:ℝ) ∧
    |(command c v .d:ℝ)| ≤ (step c v:ℝ) ∧
    |(command c v .offset:ℝ)| ≤ 1630*(step c v:ℝ) := by
  have h := Instrument.small pos (lim.trans (by norm_num)) v
  have k : (step c v:ℝ)^3 ≤ step c v := by
    simpa using pow_le_pow_of_le_one h.pos.le (h.tiny.trans h.unit) (by decide : 1 ≤ 3)
  have l := pow_nonneg h.pos.le 3
  have r := total_bound pos lim v (fun z => z.mass*z.slope) 1 zero_le_one
    (fun z m s b => by simpa using (coefficient z m s b).1)
  have d := total_bound pos lim v Ridge.mass 1 zero_le_one (fun _ m _ _ => by simpa using m.le)
  have u := total_bound pos lim v (fun z => z.mass*z.start*z.slope) 800 (by norm_num)
    (fun z m s b => by simpa using (coefficient z m s b).2)
  simp only [command,Rat.cast_pow,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,
    Rat.cast_ofNat,abs_le] at r d u ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [k,l,r,d,u]

end
end Bloom.Plan.EmitPlane.Instrument.Forge

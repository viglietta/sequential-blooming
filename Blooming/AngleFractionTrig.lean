module
public import Blooming.Rotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace Bloom.AngleFraction
noncomputable section
open Real
variable {a b x : ℝ}

theorem sine (h : 0 ≤ x) : sin x ≤ x := by
  by_cases u : x ≤ 1
  · have q := Real.sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg h])
    rw [abs_of_nonneg h] at q
    have r : x^5 ≤ x^3 := by
      calc
        _ = x^3*x^2 := by ring
        _ ≤ x^3 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ h u)
    linarith [(abs_le.mp q).2,pow_nonneg h 3]
  · exact (sin_le_one x).trans (le_of_not_ge u)

theorem cosine (h : 0 ≤ x) (l : x ≤ 1) : x*cos x ≤ sin x := by
  have w : |x| ≤ 1 := by rwa [abs_of_nonneg h]
  have q := Real.sin_bound w
  have p := Real.cos_bound w
  rw [abs_of_nonneg h] at q p
  have r : x^5 ≤ x^3 := by
    calc
      _ = x^3*x^2 := by ring
      _ ≤ x^3 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ h l)
  linarith [(abs_le.mp q).1,mul_le_mul_of_nonneg_left (abs_le.mp p).2 h,pow_nonneg h 3]

theorem cosine_pos (h : 0 ≤ x) (u : x < π/2) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],u⟩

theorem twice (h : 0 ≤ x) (u : x < π/2) : x*cos x ≤ sin x := by
  have t : x/2 ≤ 1 := by linarith [pi_div_two_le_two]
  have l : 0 ≤ x/2 := by positivity
  have q := mul_le_mul_of_nonneg_right (cosine l t) (cosine_pos l (by linarith)).le
  calc
    _ ≤ x*cos (x/2)^2 := mul_le_mul_of_nonneg_left (by
      have g := cos_two_mul' (x/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at g
      linarith [sq_nonneg (sin (x/2))]) h
    _ ≤ 2*sin (x/2)*cos (x/2) := by linarith
    _ = _ := by rw [← sin_two_mul];ring_nf

theorem tan_lower (h : 0 ≤ x) (u : x < π/2) : x ≤ tan x := by
  rw [tan_eq_sin_div_cos,le_div_iff₀ (cosine_pos h u)]
  exact twice h u

theorem secant (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < π/2) :
    b-a ≤ (tan b - tan a)*cos a ∧ tan b - tan a ≤ (b-a)*(1+(tan b)^2) := by
  have A := cosine_pos ha (lt_of_le_of_lt hab hb)
  have B := cosine_pos (ha.trans hab) hb
  have x := sub_nonneg.mpr hab
  have eq : (tan b - tan a)*cos a*cos b = sin (b-a) := by
    rw [tan_eq_sin_div_cos,tan_eq_sin_div_cos,sin_sub]
    field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ B).mp
    rw [eq]
    have q := cos_le_cos_of_nonneg_of_le_pi x (by linarith [pi_pos] : b ≤ π) (by linarith)
    exact (mul_le_mul_of_nonneg_left q x).trans (twice x (by linarith))
  · have up := cos_le_cos_of_nonneg_of_le_pi ha (by linarith [pi_pos] : b ≤ π) hab
    have z : (1+(tan b)^2)*(cos b)^2 = 1 := by
      rw [tan_eq_sin_div_cos]
      field_simp
      linarith [sin_sq_add_cos_sq b]
    have d : 0 ≤ tan b - tan a := by
      exact sub_nonneg.mpr (strictMonoOn_tan.monotoneOn
        ⟨by linarith [pi_pos],by linarith⟩ ⟨by linarith [pi_pos],hb⟩ hab)
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos B)).mp
    rw [mul_assoc,z,mul_one]
    calc
      _ = (tan b - tan a)*cos b*cos b := by ring
      _ ≤ (tan b - tan a)*cos a*cos b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up d) B.le
      _ ≤ _ := eq.le.trans (sine x)

end
end Bloom.AngleFraction
end

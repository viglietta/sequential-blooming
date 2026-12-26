module
public import Blooming.AngleFractionTrig
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section
namespace Bloom.AngleFraction
noncomputable section
open Real
variable {a b t s r : ℝ}

theorem cross_bound (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < π/2) :
    (b-a)*tan a ≤ a*(tan b-tan a) ∧
    a*(tan b-tan a) ≤ tan a*((b-a)*(1+(tan b)^2)) := by
  obtain ⟨u,v⟩ := secant ha hab hb
  have m := tan_lower ha (lt_of_le_of_lt hab hb)
  have d : 0 ≤ tan b - tan a := sub_nonneg.mpr (strictMonoOn_tan.monotoneOn
    ⟨by linarith [pi_pos],by linarith⟩ ⟨by linarith [pi_pos],hb⟩ hab)
  refine ⟨?_,mul_le_mul m v d (ha.trans m)⟩
  calc
    _ ≤ (tan b-tan a)*cos a*tan a := mul_le_mul_of_nonneg_right u (ha.trans m)
    _ = sin a*(tan b-tan a) := by
      have q := cosine_pos ha (lt_of_le_of_lt hab hb)
      rw [tan_eq_sin_div_cos a]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (sine ha) d

def fraction (t s : ℝ) := arctan (s*t)/arctan t
def parameter (t r : ℝ) := tan (r*arctan t)/t

theorem sharp (ht : 0 < t) (l : 0 ≤ s) (u : s ≤ 1) :
    0 ≤ fraction t s - s ∧ fraction t s - s ≤ s*(1-fraction t s)*t^2 := by
  have z := arctan_pos.mpr ht
  have y := arctan_nonneg.mpr (mul_nonneg l ht.le)
  have p := arctan_mono (mul_le_of_le_one_left ht.le u)
  obtain ⟨e,f⟩ := cross_bound y p (arctan_lt_pi_div_two t)
  rw [tan_arctan,tan_arctan] at e f
  constructor
  · rw [sub_nonneg,fraction,le_div_iff₀ z]
    apply (mul_le_mul_iff_left₀ ht).mp
    linarith only [e]
  · apply (mul_le_mul_iff_left₀ (mul_pos z ht)).mp
    unfold fraction
    field_simp
    apply (mul_le_mul_iff_left₀ ht).mp
    linarith only [f]

theorem error (ht : 0 < t) (l : 0 ≤ s) (u : s ≤ 1) :
    |fraction t s - s| ≤ s*(1-s)*t^2 := by
  obtain ⟨a,b⟩ := sharp ht l u
  rw [abs_of_nonneg a]
  exact b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) l) (sq_nonneg _))

theorem quarter (ht : 0 < t) (l : 0 ≤ s) (u : s ≤ 1) :
    |fraction t s - s| ≤ t^2/4 := by
  apply (error ht l u).trans
  have w : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg t)]

theorem principal (ht : 0 < t) (l : 0 ≤ r) (u : r ≤ 1) :
    0 ≤ r*arctan t ∧ r*arctan t < π/2 := by
  have h := (arctan_pos.mpr ht).le
  exact ⟨mul_nonneg l h,lt_of_le_of_lt (mul_le_of_le_one_left h u) (arctan_lt_pi_div_two t)⟩

theorem fraction_parameter (ht : 0 < t) (l : 0 ≤ r) (u : r ≤ 1) :
    fraction t (parameter t r) = r := by
  obtain ⟨x,y⟩ := principal ht l u
  rw [fraction,parameter,div_mul_cancel₀ _ ht.ne',
    arctan_tan (by linarith [pi_pos]) y,mul_div_cancel_right₀ _ (arctan_pos.mpr ht).ne']

theorem parameter_fraction (ht : 0 < t) (s : ℝ) : parameter t (fraction t s) = s := by
  rw [parameter,fraction,div_mul_cancel₀ _ (arctan_pos.mpr ht).ne',tan_arctan,
    mul_div_cancel_right₀ _ ht.ne']

theorem mono (ht : 0 < t) : StrictMono (fraction t) := by
  intro x y h
  exact div_lt_div_of_pos_right (arctan_strictMono (mul_lt_mul_of_pos_right h ht))
    (arctan_pos.mpr ht)

theorem interval (ht : 0 < t) (l : 0 < r) (u : r < 1) :
    0 < parameter t r ∧ parameter t r < 1 := by
  rw [← (mono ht).lt_iff_lt,← (mono ht).lt_iff_lt (a:=parameter t r) (b:=1)]
  rw [fraction_parameter ht l.le u.le]
  simpa [fraction,(arctan_pos.mpr ht).ne'] using And.intro l u

theorem inverse_bound (ht : 0 < t) (l : 0 < r) (u : r < 1) :
    parameter t r ≤ r ∧ r-parameter t r ≤ r*(1-r)*t^2 := by
  obtain ⟨a,b⟩ := interval ht l u
  obtain ⟨g,h⟩ := sharp ht a.le b.le
  rw [fraction_parameter ht l.le u.le,sub_nonneg] at g
  rw [fraction_parameter ht l.le u.le] at h
  exact ⟨g,h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right g (by linarith)) (sq_nonneg _))⟩

end
end Bloom.AngleFraction
end

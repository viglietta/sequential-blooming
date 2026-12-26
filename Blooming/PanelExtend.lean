import Blooming.EnvelopeFan

namespace Bloom.Cert.Ref.Axes
noncomputable section
variable {g k : Group} {p q : Data}

theorem robust_start (hp : Brackets (domain g) p) :
    -(47/100) < result p false ∧ result p false < -(17/100) := by
  have e := abs_lt.mp (near_level hp false)
  have h : (-465 : ℝ) ≤ level g false ∧ (level g false:ℝ) ≤ -174 := by
    cases g <;> norm_num [level]
  constructor <;> linarith only [e,h]

theorem across (hp : Brackets (domain g) p) (hq : Brackets (domain k) q)
    (lt : rank g < rank k) (z : Bool) :
    result p z - result q z ≤ 22 * (result p (!z) - result q (!z)) := by
  have h : (level g z:ℝ) - level k z ≤ 315 := by
    cases g <;> cases k <;> cases z <;> norm_num [level]
  linarith only [h,abs_lt.mp (near_level hp z),abs_lt.mp (near_level hq z),
    between hp hq lt (!z)]

theorem within {δ : ℝ} (hp : Brackets (domain g) p) (hq : Brackets (domain g) q)
    (eq : same p q) (pos : 0 < δ) (lo : δ ≤ q .b-p .b)
    (x : |p .a-q .a| ≤ δ/2500) (y : |p .c-q .c| ≤ δ/2500) (z : Bool) :
    result p z - result q z ≤ 22 * (result p (!z) - result q (!z)) := by
  have pair (r : Bool) :
      9/10 * (q .b-p .b) ≤ result p r - result q r ∧
      result p r - result q r ≤ 4 * (q .b-p .b) := by
    obtain ⟨a,b,c,u,v,w,t⟩ := steps hp hq eq r
    have prod {a r : ℝ} (h : |a| ≤ 2/5) (j : |r| ≤ δ/2500) :
        -(2/5 * (δ/2500)) ≤ a*r ∧ a*r ≤ 2/5 * (δ/2500) := by
      rw [← abs_le,abs_mul]
      exact mul_le_mul h j (abs_nonneg _) (by norm_num)
    have e := mul_le_mul_of_nonneg_right v.1 (pos.le.trans lo)
    have h := mul_le_mul_of_nonneg_right v.2 (pos.le.trans lo)
    constructor <;> linarith only [t,e,h,prod u x,prod w y,pos,lo]
  linarith only [pair z,pair (!z),pos,lo]

theorem extend {r : ℝ} (l : 787 ≤ r) (u : r ≤ 833)
    (pos : ∀ z, result q z < result p z)
    (ratio : ∀ z, result p z - result q z ≤ 22 * (result p (!z) - result q (!z))) :
    height q r < height p r := by
  rcases le_or_gt r 788 with lo|lo
  · have m := mul_le_mul_of_nonneg_left (show 788-r ≤ 1 by linarith)
      (sub_nonneg.mpr (pos true).le)
    have h := mul_le_mul_of_nonneg_right (show 44 ≤ 832-r by linarith)
      (sub_nonneg.mpr (pos false).le)
    have t := ratio true
    simp only [Bool.not_true] at t
    linarith only [affine p r,affine q r,h,m,t,pos false]
  rcases le_or_gt r 832 with hi|hi
  · exact sub_pos.mp (gap lo.le hi (fun z => sub_pos.mpr (pos z)))
  have m := mul_le_mul_of_nonneg_left (show r-832 ≤ 1 by linarith)
    (sub_nonneg.mpr (pos false).le)
  have h := mul_le_mul_of_nonneg_right (show 44 ≤ r-788 by linarith)
    (sub_nonneg.mpr (pos true).le)
  have t := ratio false
  simp only [Bool.not_false] at t
  linarith only [affine p r,affine q r,h,m,t,pos true]

end
end Bloom.Cert.Ref.Axes

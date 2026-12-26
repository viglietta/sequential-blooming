import Blooming.AngularSmallSenseScale
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}

def drop (a b : ℝ) := b^2 / (a + Real.sqrt (a^2+b^2))

theorem drop_close {a₀ a b v u P D e : ℝ} (big : 1 ≤ L) (a1 : 1 ≤ a)
    (da : |a - a₀| ≤ L*u) (dv : |b-v| ≤ 2*(L*D))
    (w : |v| ≤ 24*u) (v2 : v^2 = 2*a₀*P) (p : |P| ≤ D)
    (d : L*D ≤ u) (scale : L*D*u ≤ e) :
    |drop a b - P| ≤ 128*e := by
  have ub : 0 ≤ u := by linarith only [(abs_nonneg v).trans w]
  have le : u ≤ L*u := le_mul_of_one_le_left ub big
  have b1 : |b| ≤ 26*u := by
    linarith only [d,
      show |b| ≤ |b-v|+|v| by simpa only [sub_add_cancel] using abs_add_le (b-v) v,dv,w]
  have bv : |b+v| ≤ 50*u := by linarith only [abs_add_le b v,b1,w]
  have e₁ : |b^2 - v^2| ≤ 100*e := by
    rw [sq_sub_sq,abs_mul]
    linarith only [scale,mul_le_mul bv dv (abs_nonneg _) (by positivity)]
  let t := Real.sqrt (a^2+b^2)
  have s : a ≤ t := by
    rw [← Real.sqrt_sq (show 0 ≤ a by linarith only [a1])]
    exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg b])
  have z : t ≤ a + |b| := by
    apply Real.sqrt_le_iff.mpr
    have ap : 0 ≤ a := by linarith only [a1]
    exact ⟨by positivity,by nlinarith only [sq_abs b,mul_nonneg ap (abs_nonneg b)]⟩
  have k : |a+t-2*a₀| ≤ 28*(L*u) := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp da,s,z,b1,le,ub]
  have e₂ : |(a+t-2*a₀)*P| ≤ 28*e := by
    rw [abs_mul]
    linarith only [mul_le_mul k p (abs_nonneg _) ((abs_nonneg _).trans k),scale]
  have den : 1 ≤ a+t := by linarith only [a1,s]
  unfold drop
  rw [div_sub' (by linarith only [den] : a+t ≠ 0),abs_div,abs_of_pos (by
    linarith only [den] : 0 < a+t)]
  apply (div_le_self (abs_nonneg _) den).trans
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp e₁,abs_le.mp e₂,v2]

end
end Bloom.Angular.Sense

import Blooming.AngleFractionPause
import Blooming.ScaleBudget

namespace Bloom.AngleFraction
noncomputable section
open Scale MachineGraph Reading Logic
variable {B c ρ t M D x y s : ℝ}

theorem small_error (a : Small B c ρ) (_p : 0 ≤ M) (b : M ≤ B)
    (l : 0 ≤ t) (u : t ≤ 2*halfTangent M ρ) (d : D ≤ B) :
    D*t^2 ≤ 9/4000000 := by
  have h := a.budget
  have v := a.pos
  have rr := a.tiny.trans a.unit
  have cc := pow_le_one₀ a.positive.le a.unit (n:=2)
  have lim : err B ρ ≤ 1 := a.error_limit.trans
    ((mul_le_of_le_one_left (pow_nonneg v.le 4) cc).trans (pow_le_one₀ v.le rr))
  have w : err B ρ*ρ^2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) lim).trans (pow_le_one₀ v.le rr)
  have m := mul_le_mul_of_nonneg_right b (pow_nonneg v.le 4)
  have g : t ≤ 3*B*ρ^4/2000 := by
    unfold halfTangent eps at u
    linarith
  calc
    _ ≤ B*(3*B*ρ^4/2000)^2 := mul_le_mul d (pow_le_pow_left₀ l g 2) (sq_nonneg _) h.le
    _ = (9/4000000)*(err B ρ*ρ^2) := by unfold err;ring
    _ ≤ _ := mul_le_of_le_one_right (by norm_num) w

theorem affine_error (ht : 0 < t) (l : 0 ≤ s) (u : s ≤ 1) :
    |mix (fraction t s) x y - mix s x y| ≤ |y-x| * (t^2/4) := by
  rw [show mix (fraction t s) x y - mix s x y = (y-x)*(fraction t s-s) by
    unfold mix;ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (quarter ht l u) (abs_nonneg _)

theorem affine_scale (a : Small B c ρ) (p : 0 ≤ M) (b : M ≤ B)
    (ht : 0 < t) (u : t ≤ 2*halfTangent M ρ) (d : |y-x| ≤ B)
    (sl : 0 ≤ s) (su : s ≤ 1) :
    |mix (fraction t s) x y - mix s x y| ≤ 9/16000000 := by
  linarith only [affine_error (x:=x) (y:=y) ht sl su,small_error a p b ht.le u d]

theorem tracks {gain actual : ℝ} (a : Small B c ρ) (p : 0 ≤ M) (b : M ≤ B)
    (ht : 0 < t) (u : t ≤ 2*halfTangent M ρ) (d : |y-x| ≤ B)
    (sl : 0 ≤ s) (su : s ≤ 1) (w : 0 < gain)
    (h : |actual-gain*mix (fraction t s) x y| ≤ gain/200) :
    Reads (mix s x y) actual := by
  have r := mul_le_mul_of_nonneg_left (affine_scale a p b ht u d sl su) w.le
  rw [← abs_of_pos w,← abs_mul] at r
  rw [abs_of_pos w] at r
  refine ⟨gain,w,?_⟩
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h,abs_le.mp r]

variable {m : Nat} {A : Type} [DecidableEq A] {v : Test m A}
    {f : Word m} {i : A} {z : A → Bool}

theorem design (b : Bounds v) (p : Spare.Prepared v f i z)
    (a : Small (scaleBudget v) c ρ) (ht : 0 ≤ t)
    (u : t ≤ 2*halfTangent (Logic.M v) ρ) :
    (Spare.weight v i:ℝ)*t^2 ≤ 1/4 := by
  obtain ⟨x,y,g,r⟩ := p.inputs b
  have q := (ranges v).2.2.2.2
  have w : 0 ≤ (Logic.M v:ℝ) := by linarith
  have m : (Logic.M v:ℝ) ≤ scaleBudget v := by linarith
  have d : (Spare.weight v i:ℝ) ≤ scaleBudget v := by linarith
  exact (small_error a w m ht u d).trans (by norm_num)

end
end Bloom.AngleFraction

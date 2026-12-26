import Blooming.OpeningPlane
import Blooming.RawSolidSwing

namespace Bloom.Spatial.Branch
noncomputable section

theorem axis {a b : V} (ha : 0 < sq a) (hb : 0 < sq b) (h : 0 < dot a b) :
    ∃ k : ℝ, 0 < k ∧ k * (2 * dot a b) ≤ 1 ∧ vector (dir a) (dir b) = k • cross a b := by
  have pa := mag_pos ha
  have pb := mag_pos hb
  have den : 0 < mag a * mag b + dot a b := by positivity
  have cs : dot a b ≤ mag a * mag b := by
    have s := nonneg (cross a b)
    rw [swing_cross,← mag_sq a,← mag_sq b,← mul_pow] at s
    nlinarith only [s,h,mul_pos pa pb]
  refine ⟨(mag a * mag b + dot a b)⁻¹, inv_pos.mpr den,?_,?_⟩
  · rw [inv_mul_le_iff₀ den]
    linarith
  rw [vector,dir,dir,left_scale,cross_smul,smul_smul,smul_smul,dot_left,dot_right]
  congr 1
  have hp : 0 < 1 + 1 / mag a * (1 / mag b * dot a b) := by positivity
  field_simp

def drift (n u : V) := cross n u
def finish (n a b : V) :=
  let u := cross a b
  (2 * dot a b) • drift n u + cross (drift n u) u

theorem cycle (x y z : V) : dot x (cross y z) = dot (cross x y) z := by
  simp only [dot,cross]
  ring

theorem progress {a b n x : V} (ha : 0 < sq a) (hb : 0 < sq b) (h : 0 < dot a b)
    (c : 0 < dot (drift n (cross a b)) x) (d : 0 < dot (finish n a b) x)
    {t : ℝ} (lo : 0 < t) (hi : t ≤ 1) :
    dot n x < dot n (turn (vector (dir a) (dir b)) t x) := by
  obtain ⟨k,pos,cap,eq⟩ := axis ha hb h
  let u := cross a b
  let w := k • u
  let C := dot (drift n u) x
  let D := dot (cross (drift n u) u) x
  have good : 0 < 2 * dot a b * C + D := by
    simp only [finish,show ∀ p q v : V, dot (p+q) v = dot p v + dot q v from
      fun p q v => by simp [dot]; ring,dot_left] at d
    exact d
  have p : 0 < C + t * k * D := by
    have r : 0 ≤ 1 - t * (k * (2 * dot a b)) :=
      sub_nonneg.mpr ((mul_le_of_le_one_left (by positivity) hi).trans cap)
    have l : 0 < C := c
    linarith only [mul_pos (mul_pos lo pos) good,mul_nonneg r l.le]
  have e : dot n (turn w t x) =
      dot n x + (2*t/denom w t)*k*(C+t*k*D) := by
    rw [turn,Corner.plus,Corner.plus,dot_right,dot_right]
    have p1 : dot n (cross w x) = k * C := by
      rw [show w = k • u from rfl,left_scale,dot_right,cycle]; rfl
    have p2 : dot n (cross w (cross w x)) = k * (k * D) := by
      rw [show w = k • u from rfl,left_scale,dot_right,cycle,left_scale,dot_right,cycle]; rfl
    rw [p1,p2]
    ring
  rw [eq]
  change dot n x < dot n (turn w t x)
  rw [e]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos
    (div_pos (by positivity) (denom_pos w t)) pos) p)

end
end Bloom.Spatial.Branch

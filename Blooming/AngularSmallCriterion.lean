import Blooming.AngularSmallAxis
import Blooming.IntegerOpening

namespace Bloom.Angular
open Spatial Plan Plan.IntegerHull Pattern
noncomputable section

theorem half_sq {a b : V} (u : Spatial.sq a = 1) (v : Spatial.sq b = 1)
    (p : 0 < 1+dot a b) :
    Spatial.sq (vector a b) = (1-dot a b)/(1+dot a b) := by
  rw [vector,square_scale,swing_cross,u,v]
  field_simp
  ring

theorem angle_iff {a b : V} {t : ℝ} (ha : 0 < mag a) (hb : 0 < mag b)
    (p : 0 < 1+dot (dir a) (dir b)) (w : 1 < 4*t) :
    t * Spatial.sq (vector (dir a) (dir b)) ≤ 1/4 ↔
    0 ≤ dot a b ∧
      (4*t-1)^2 * (Spatial.sq a * Spatial.sq b) ≤ (4*t+1)^2 * (dot a b)^2 := by
  have sa : 0 < Spatial.sq a := by rw [←mag_sq];exact pow_pos ha _
  have sb : 0 < Spatial.sq b := by rw [←mag_sq];exact pow_pos hb _
  have m : 0 < 4*t+1 := by linarith
  have l : 0 < (4*t-1)*(mag a * mag b) := mul_pos (by linarith) (mul_pos ha hb)
  have d : dot (dir a) (dir b) = dot a b / (mag a * mag b) := by
    rw [dir,dir,dot_left,dot_right];ring
  rw [half_sq (dir_unit sa) (dir_unit sb) p,←mul_div_assoc,
    div_le_div_iff₀ p (by norm_num)]
  have q : t*(1-dot (dir a) (dir b))*4 ≤ 1*(1+dot (dir a) (dir b)) ↔
      4*t-1 ≤ (4*t+1)*dot (dir a) (dir b) := by constructor <;> intro h <;> linarith
  rw [q,d,←mul_div_assoc,le_div_iff₀ (mul_pos ha hb),←mag_sq,←mag_sq,←mul_pow,
    ←mul_pow,←mul_pow]
  constructor
  · intro e
    have pos : 0 ≤ dot a b := nonneg_of_mul_nonneg_right (l.le.trans e) m
    exact ⟨pos,pow_le_pow_left₀ l.le e 2⟩
  rintro ⟨pos,h⟩
  exact le_of_sq_le_sq h (mul_nonneg m.le pos)

variable {n : Nat}
def smallCheck (d : Data n) (i : Fin (n+16)) (k : Nat) : Bool :=
  let a := d.plane (face i.succ)
  let b := d.plane (face ((Pattern.tree n).parent i))
  decide (0 ≤ lhs a b) &&
    decide ((4*(k:ℤ)-1)^2 * (lhs a a * lhs b b) ≤ (4*(k:ℤ)+1)^2*(lhs a b)^2)

theorem check_iff {d : Data n} (s : d.raw.Signs) (i : Fin (n+16)) (k : Nat) (pos : 1 ≤ k) :
    smallCheck d i k = true ↔ (k:ℝ) * (AngleFraction.tangent (s.body.hinge i))^2 ≤ 1/4 := by
  have m : (1:ℝ) ≤ k := by exact_mod_cast pos
  rw [AngleFraction.square]
  let a := d.plane (face i.succ)
  let b := d.plane (face ((Pattern.tree n).parent i))
  have ha : 0 < mag (Target.real (IntegerHull.normal a)) := mag_pos (s.normal_pos (face i.succ))
  have hb : 0 < mag (Target.real (IntegerHull.normal b)) := mag_pos (s.normal_pos (face ((Pattern.tree n).parent i)))
  change smallCheck d i k = true ↔ (k:ℝ) * Spatial.sq
    (vector (dir (Target.real (IntegerHull.normal a))) (dir (Target.real (IntegerHull.normal b)))) ≤ 1/4
  rw [angle_iff (t:=k) ha hb (s.adjacent i) (by linarith)]
  simp only [a,b,smallCheck,Bool.and_eq_true,decide_eq_true_eq,Spatial.sq,←Raw.cast_dot,qq]
  norm_cast

end
end Bloom.Angular

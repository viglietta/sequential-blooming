import Blooming.PhysicalTest

namespace Bloom.PhysicalLock
noncomputable section
open Spatial
variable {n : Nat} {d : Solid n} {b : Fin (n+1)}

structure Triangle (d : Solid n) (b : Fin (n+1)) where
  u : V
  v : V
  w : V
  first : d.onFace b u
  second : d.onFace b v
  third : d.onFace b w
  along : V
  side : V
  base : dot side (v-u) = 0
  length : 0 < dot along (v-u)
  width : 0 < dot side (w-u)

namespace Triangle
variable (t : Triangle d b)

def g (p : V) := dot t.side (p-t.u)
def z (p : V) := dot t.along (p-t.u)
def size := t.z t.v * t.g t.w
def right (p : V) := t.z p*t.g t.w - t.z t.w*t.g p
def cap (p : V) := t.g p*t.z t.v
def left (p : V) := t.size - t.right p - t.cap p

theorem positive : 0 < t.size := mul_pos t.length t.width

theorem full : dot (d.plane b) (cross t.side t.along) ≠ 0 := by
  have m := Corner.det (d.plane b) t.side t.along (d.plane b) (t.v-t.u) (t.w-t.u)
  rw [show dot (d.plane b) (d.plane b) = 1 from d.unit b,
    Solid.dot_diff (d.plane b) t.v,Solid.dot_diff (d.plane b) t.w,
    t.second.2,t.first.2,t.third.2,t.base] at m
  intro h
  rw [h] at m
  linarith only [m,mul_pos t.width t.length]

theorem bary {p : V} (e : dot (d.plane b) p = d.offset b) :
    t.size • (p-t.u) = t.right p • (t.v-t.u) + t.cap p • (t.w-t.u) := by
  apply sub_eq_zero.mp
  apply Corner.vanish t.full
  · simp only [Solid.dot_diff,Corner.mul,Corner.plus,e,t.first.2,t.second.2,t.third.2]
    ring
  · rw [Solid.dot_diff,Corner.plus,Corner.mul,Corner.mul,Corner.mul,t.base]
    unfold size right cap g
    ring
  · rw [Solid.dot_diff,Corner.plus,Corner.mul,Corner.mul,Corner.mul]
    unfold size right cap z
    ring

theorem slack {p : V} (e : dot (d.plane b) p = d.offset b) (i : Fin (n+1)) :
    t.size * (d.offset i - dot (d.plane i) p) =
      t.left p * (d.offset i - dot (d.plane i) t.u) +
      t.right p * (d.offset i - dot (d.plane i) t.v) +
      t.cap p * (d.offset i - dot (d.plane i) t.w) := by
  have m := congrArg (dot (d.plane i)) (t.bary e)
  rw [Corner.mul,Corner.plus,Corner.mul,Corner.mul] at m
  simp only [Solid.dot_diff] at m
  unfold left
  linear_combination -m

private theorem positive_sum {x y z a c e : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z)
    (u : 0 ≤ a) (v : 0 ≤ c) (w : 0 ≤ e) {X Y Z : ℝ}
    (pos : 0 < X*a+Y*c+Z*e) : 0 < x*a+y*c+z*e := by
  have l := mul_nonneg x0.le u
  have r := mul_nonneg y0.le v
  have m := mul_nonneg z0.le w
  rcases u.eq_or_lt with ua|ua
  · rcases v.eq_or_lt with vb|vb
    · rcases w.eq_or_lt with wc|wc
      · simp [←ua,←vb,←wc] at pos
      · exact add_pos_of_nonneg_of_pos (add_nonneg l r) (mul_pos z0 wc)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos l (mul_pos y0 vb)) m
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos x0 ua) r) m

theorem inside (input : d.Input) {p : V} (e : dot (d.plane b) p = d.offset b)
    (l : 0 < t.left p) (r : 0 < t.right p) (g : 0 < t.g p) : d.inside b p := by
  obtain ⟨q,h⟩ := input.facets b
  have strict (i : Fin (n+1)) (m : i ≠ b) : dot (d.plane i) p < d.offset i := by
    have pos := mul_pos t.positive (sub_pos.mpr (h.2 i m))
    rw [t.slack h.1.2] at pos
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ t.positive.le
    rw [t.slack e]
    exact positive_sum l r (mul_pos g t.length) (sub_nonneg.mpr (t.first.1 _))
      (sub_nonneg.mpr (t.second.1 _)) (sub_nonneg.mpr (t.third.1 _)) pos
  refine ⟨⟨?_,e⟩,strict⟩
  intro i
  by_cases m : i = b
  · exact m.symm ▸ e.le
  exact (strict i m).le

end Triangle
end
end Bloom.PhysicalLock

import Blooming.PhysicalLockTriangle

namespace Bloom.PhysicalLock
noncomputable section
open Spatial
variable {n : Nat} {d : Solid n} {s : Fin n → Time}

structure Ray (d : Solid n) (s : Fin n → Time) where
  a : Fin (n+1)
  b : Fin (n+1)
  distinct : a ≠ b
  x : V
  y : V
  first : d.onFace a x
  second : d.onFace a y
  scale : ℝ
  triangle : Triangle d b

namespace Ray
variable (r : Ray d s)

def q (p : V) := r.scale * d.signed s r.a r.b p
def g (p : V) := r.triangle.g (d.relative s r.a r.b p)
def C := -r.g r.y / r.q r.y
def ratio := -r.q r.x / (r.q r.y - r.q r.x)
def contact := mix r.x r.y r.ratio
def point := d.relative s r.a r.b r.contact

def Covered := 0 < r.triangle.left r.point ∧ 0 < r.triangle.right r.point

theorem interpolation (t : ℝ) :
    r.g (mix r.x r.y t) = (1-t)*r.g r.x + t*r.g r.y := by
  unfold g Triangle.g
  rw [Solid.rel_mix,Solid.dot_diff,mix_dot,Solid.dot_diff,Solid.dot_diff]
  ring

theorem interpolate_edge (l : r.q r.x < 0) (u : 0 < r.q r.y) :
    r.triangle.g r.point = r.q r.y/(r.q r.y-r.q r.x) * (r.g r.x + r.C*r.q r.x) := by
  change r.g (mix r.x r.y r.ratio) = _
  have h := sub_pos.mpr (l.trans u)
  rw [r.interpolation,C,ratio]
  field_simp
  ring

theorem scalar (u : 0 < r.q r.y) : r.scale ≠ 0 := by
  unfold q at u
  intro h
  simp [h] at u

theorem on_plane (l : r.q r.x < 0) (u : 0 < r.q r.y) :
    dot (d.plane r.b) r.point = d.offset r.b := by
  have h : r.q r.contact = 0 := by
    have f := sub_pos.mpr (l.trans u)
    have a : r.q r.contact = (1-r.ratio)*r.q r.x+r.ratio*r.q r.y := by
      unfold q contact
      rw [Solid.sign_mix]
      ring
    rw [a,ratio]
    field_simp
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (r.scalar u))

theorem pierce (input : d.Input) (l : r.q r.x < 0) (u : 0 < r.q r.y)
    (side : r.Covered) (g : 0 < r.triangle.g r.point) : ¬ d.motion.Clear s := by
  have f := sub_pos.mpr (l.trans u)
  have bound : r.ratio < 1 := by rw [ratio,div_lt_iff₀ f];linarith only [u]
  have m := Solid.blend r.first r.second
    (show 0 ≤ r.ratio from div_nonneg (neg_nonneg.mpr l.le) f.le) bound.le
  have h := r.triangle.inside input (r.on_plane l u) side.1 side.2 g
  unfold q at l u
  rcases (r.scalar u).lt_or_gt with a|a
  · exact Solid.crossing r.distinct (input.facets _) r.second r.first
      (neg_of_mul_pos_right u a.le) (pos_of_mul_neg_right l a.le) m h
  · exact Solid.crossing r.distinct (input.facets _) r.first r.second
      (neg_of_mul_neg_right l a.le) (pos_of_mul_pos_right u a.le) m h

theorem upper (input : d.Input) (clear : d.motion.Clear s)
    (l : r.q r.x < 0) (u : 0 < r.q r.y) (side : r.Covered) :
    r.g r.x + r.C*r.q r.x ≤ 0 := by
  apply le_of_not_gt
  intro h
  refine r.pierce input l u side ?_ clear
  rw [r.interpolate_edge l u]
  exact mul_pos (div_pos u (sub_pos.mpr (l.trans u))) h

theorem lower (input : d.Input) (clear : d.motion.Clear s) (u : 0 < r.q r.y)
    (localize : r.q r.x < 0 → r.Covered ∧ 0 < r.triangle.g r.point) :
    0 ≤ r.q r.x := by
  apply le_of_not_gt
  intro h
  exact r.pierce input h u (localize h).1 (localize h).2 clear

end Ray
end
end Bloom.PhysicalLock

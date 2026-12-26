import Blooming.RawSolidSwing
import Blooming.RealizeSpine
import Blooming.CornerAngle
import Blooming.MeshScale

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan
noncomputable section
variable {n : Nat} {r : Raw n} {f : Mesh.Frame n} {κ : ℝ}

theorem angle_bound {a b : V} (ha : 1/4 ≤ mag a) (hb : 1/4 ≤ mag b)
    (jump : mag (a-b) ≤ 1/4) :
    mag (vector (dir a) (dir b)) ≤ 4*mag (a-b) := by
  have pos : 0 < mag a := by linarith
  have p : 0 < mag b := by linarith
  have orth : 0 ≤ dot a b := by
    have g : mag (a-b)^2 = mag a^2 + mag b^2 - 2*dot a b := by
      simp only [mag_sq,Spatial.sq,dot,Prod.fst_sub,Prod.snd_sub]; ring
    nlinarith only [g,pow_le_pow_left₀ (mag_nn _) (jump.trans ha) 2,sq_nonneg (mag b)]
  have h : 0 ≤ dot (dir a) (dir b) := by
    rw [dir,dir,dot_left,dot_right]
    exact mul_nonneg (one_div_pos.mpr pos).le (mul_nonneg (one_div_pos.mpr p).le orth)
  have short : mag (vector (dir a) (dir b)) ≤ mag (cross (dir a) (dir b)) :=
    Real.sqrt_le_sqrt (swing_vector h)
  refine short.trans ?_
  have c : cross a b = cross (a-b) b := by ext <;> simp [cross] <;> ring
  rw [dir,dir,left_scale,cross_smul,c,mag_scale (one_div_pos.mpr pos),
    mag_scale (one_div_pos.mpr p)]
  calc
    _ ≤ (1/mag a)*(1/mag b*(mag (a-b)*mag b)) := by
      gcongr
      exact mag_cross ..
    _ = 1/mag a * mag (a-b) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mpr (by linarith)) (mag_nn _)

def Copies (r : Raw n) (j : Face n) (a : V) :=
  ∃ t : ℝ, 0 < t ∧ Target.real (r.normal j) = t • a

theorem Copies.eq {j : Face n} {a : V} (e : Copies r j a) :
    r.plane j = dir a := by
  obtain ⟨t,h,z⟩ := e
  rw [Raw.plane,z,dir_scale h]

theorem axis_eq (s : r.Signs) (i : Pattern.Hinge n) :
    (s.body.hinge (idx i)).w = vector (r.plane (some i)) (r.plane (parent i)) := by
  change vector (s.body.plane (number (some i)))
    (s.body.plane ((Pattern.tree n).parent (idx i))) = _
  rw [tree_parent,s.plane_eq,s.plane_eq]

theorem tilt (s : r.Signs) (i : Pattern.Hinge n) {a b : V} (child : Copies r (some i) a)
    (prior : Copies r (parent i) b) (ha : 1/4 ≤ mag a) (hb : 1/4 ≤ mag b)
    (jump : mag (a-b) ≤ 1/4) :
    mag (s.body.hinge (idx i)).w ≤ 4*mag (a-b) := by
  rw [axis_eq,child.eq,prior.eq]
  exact angle_bound ha hb jump

end
end Bloom.Angular.Fan

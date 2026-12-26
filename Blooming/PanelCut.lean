import Blooming.PanelSix
import Blooming.PanelProfile

namespace Bloom.Angular.Fan
open Spatial Pattern Plan Plan.EmitPlane Target Panel.Strip
noncomputable section
variable {n : Nat} {b : Seed n}

theorem truncated {x y z l r m : ℝ} (h : -y ≤ 0)
    (c : -1215*x + 4230*y + -162*z ≤ 0)
    (cut : 2*x + -15*z = -1/1000)
    (roof : l*x + r*y + m*z ≤ 0)
    (a : 200000 ≤ l) (w : -200000 ≤ r) (g : -23000 ≤ m) :
    mag (x,y,z) ≤ 100 := by
  have low : -1 ≤ x := by linarith only [h,c,cut]
  have high : x ≤ 1 := by
    by_contra! i
    linarith only [h,c,cut,roof,i,
      mul_le_mul_of_nonneg_right a (show 0 ≤ x by linarith only [i]),
      mul_le_mul_of_nonneg_right w (show 0 ≤ y by linarith only [h]),
      mul_le_mul_of_nonneg_right g (show 0 ≤ z by linarith only [cut,i])]
  have t : -1 ≤ z ∧ z ≤ 1 := by constructor <;> linarith only [cut,low,high]
  have u : -1 ≤ y ∧ y ≤ 1 := by constructor <;> linarith only [c,h,t,high]
  have e := mag_sq ((x,y,z) : V)
  simp only [Spatial.sq,dot] at e
  have q (a : ℝ) (l : -1 ≤ a) (v : a ≤ 1) : a*a ≤ 1 := by nlinarith
  nlinarith only [e,q x low high,q y u.1 u.2,q z t.1 t.2]

theorem Fine.cut (i : Fine b) (s : b.planes.Positive) {x : V}
    (v : s.body.onFace (smallFace n) x) : mag x ≤ 100 := by
  have u := (s.signs.contained _).mp v.1
  have c := u (label .C)
  have h := u H
  have q := u (label .Q)
  have p := v.2
  change dot (s.signs.body.plane (number (label .Z))) x =
    s.signs.body.offset (number (label .Z)) at p
  rw [s.signs.plane_eq,s.signs.offset_eq,Raw.plane_dot,Raw.level] at p
  have e := mul_left_cancel₀ (s.signs.factor_pos _).ne' p
  change dot (real ((-1215,4230,-162):PointQ)) x ≤ ((0:ℚ):ℝ) at c
  change dot (real ((0,-1,0):PointQ)) x ≤ ((0:ℚ):ℝ) at h
  change dot (real ((2,0,-15):PointQ)) x = ((-1/1000:ℚ):ℝ) at e
  change dot (real b.S) x ≤ ((0:ℚ):ℝ) at q
  rw [Seed.S,transport_smul,dot_left,Rat.cast_zero] at q
  have v₀ := nonpos_of_mul_nonpos_right q (by linarith only [i.s] : (0:ℝ)<b.sScale)
  norm_num [real,dot] at c h e
  refine truncated (x:=x.1) (y:=x.2.1) (z:=x.2.2) (neg_nonpos.mpr h) (by linarith only [c])
    (by linarith only [e]) v₀ ?_ ?_ ?_
  all_goals
    norm_num [real,Seed.S₀,EmitPlane.Support.fixedE,Planes.wedge]
    linarith only [i.u]

theorem Fine.six (i : Fine b) (s : b.planes.Positive) : SixSmall s.table := by
  intro j m
  apply i.cut s
  apply (s.table.meets (core_mem n j) (label .Z)).mpr
  simp only [smallList,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [core,fixed,corners]

end
end Bloom.Angular.Fan

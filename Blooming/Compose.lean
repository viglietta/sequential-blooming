module
public import Blooming.Frame
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace Bloom.Spatial
noncomputable section
def mag (a : V) := Real.sqrt (sq a)
def dir (a : V) : V := (1/mag a) • a

theorem dot_swap (a b : V) : dot a b = dot b a := by unfold dot;ring
theorem left_scale (a b : V) (s : ℝ) : cross (s • a) b = s • cross a b := by
  ext <;> simp [cross] <;> ring
theorem dot_left (a b : V) (s : ℝ) : dot (s • a) b = s*dot a b := by
  simp [dot];ring
theorem dot_right (a b : V) (s : ℝ) : dot a (s • b) = s*dot a b := by
  simp [dot];ring
theorem dot_plus (a b c : V) : dot a (b+c) = dot a b + dot a c := by
  simp [dot];ring
theorem dot_minus (a b c : V) : dot a (b-c) = dot a b - dot a c := by
  simp [dot];ring
theorem dot_perp (a b : V) : dot a (cross a b) = 0 := by
  simp [dot,cross];ring
theorem cross_sq (a b : V) :
    cross a (cross a b) = dot a b • a - sq a • b := by
  ext <;> simp [dot,cross,sq] <;> ring
theorem square_scale (a : V) (r : ℝ) : sq (r • a) = r^2*sq a := by
  unfold sq;rw [dot_left,dot_right];ring

theorem mag_sq (a : V) : mag a ^ 2 = sq a := Real.sq_sqrt (nonneg _)
theorem mag_pos {a : V} (h : 0 < sq a) : 0 < mag a := Real.sqrt_pos.mpr h
theorem mag_scale {s : ℝ} (h : 0 < s) (a : V) : mag (s • a) = s*mag a := by
  rw [mag,square_scale,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq h.le];rfl
theorem dir_scale {s : ℝ} (h : 0 < s) (a : V) : dir (s • a) = dir a := by
  rw [dir,mag_scale h,smul_smul,dir]
  congr 1
  rw [one_div,one_div,mul_inv_rev, mul_assoc,inv_mul_cancel₀ h.ne',mul_one]
theorem dir_unit {a : V} (h : 0 < sq a) : sq (dir a) = 1 := by
  rw [dir,square_scale,div_pow,mag_sq]
  field_simp
theorem mag_unit {a : V} (h : sq a = 1) : mag a = 1 := by simp [mag,h]
theorem reconstruct {a : V} (h : 0 < sq a) : mag a • dir a = a := by
  rw [dir,smul_smul,mul_one_div,div_self (mag_pos h).ne',one_smul]

theorem turn_smul (a v : V) (r t : ℝ) :
    turn a r (t • v) = t • turn a r v := by
  rw [turn,cross_smul,cross_smul,turn]
  simp only [smul_add,smul_smul]
  rw [mul_comm t,mul_comm t]

theorem turn_plus (a b c : V) (r : ℝ) :
    turn a r (b+c) = turn a r b + turn a r c := by
  rw [turn,turn,turn,cross_add,cross_add]
  ext <;> simp <;> ring

theorem turn_scale (a v : V) (r t : ℝ) :
    turn (t • a) r v = turn a (r*t) v := by
  apply unique (cayley ..)
  unfold Equation
  rw [left_scale,smul_smul]
  exact cayley ..

theorem axis_component (a v : V) (r : ℝ) : dot a (turn a r v) = dot a v := by
  have s := congrArg (dot a) (cayley a r v)
  rw [dot_minus,dot_right,dot_perp,mul_zero] at s
  exact sub_eq_zero.mp s

theorem axis_cross (a v : V) (r : ℝ) : turn a r (cross a v) = cross a (turn a r v) := by
  rw [turn,turn,cross_add,cross_add,cross_smul,cross_smul]

theorem decompose {a : V} (h : sq a = 1) (v : V) :
    v = dot a v • a + cross (cross a v) a := by
  rw [double_cross,show dot a a = 1 from h,one_smul,dot_swap v a,add_sub_cancel]

theorem compose {a : V} (h : sq a = 1) (x : V) (k t : ℝ) (nz : 1+k*t ≠ 0) :
    turn a ((k-t)/(1+k*t)) x = turn a (-t) (turn a k x) := by
  let y := turn a k x
  let z := turn a (-t) y
  have sy : y-x = k • cross a (y+x) := cayley ..
  have sz : z-y = (-t) • cross a (z+y) := cayley ..
  have zy := congrArg (cross a) sz
  have yx := congrArg (cross a) sy
  rw [cross_sub,cross_smul,cross_sq,h,one_smul,dot_plus,
    show dot a z = dot a y from axis_component ..] at zy
  rw [cross_sub,cross_smul,cross_sq,h,one_smul,dot_plus,
    show dot a x = dot a y from (axis_component ..).symm] at yx
  rw [cross_add] at sy sz
  apply unique (cayley ..)
  change z-x = _ • cross a (z+x)
  rw [cross_add]
  generalize cross a x = u, cross a y = v, cross a z = w, dot a y = m at *
  have e : (1+k*t) • (z-x) = (k-t) • (w+u) := by
    simp [Prod.ext_iff] at sy sz zy yx
    ext <;> simp
    · linear_combination sy.1 + sz.1 - k * zy.1 - t * yx.1
    · linear_combination sy.2.1 + sz.2.1 - k * zy.2.1 - t * yx.2.1
    · linear_combination sy.2.2 + sz.2.2 - k * zy.2.2 - t * yx.2.2
  have j := congrArg (fun b : V => (1+k*t)⁻¹ • b) e
  simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul,div_eq_mul_inv,mul_comm (k-t)] using j

end
end Bloom.Spatial
end

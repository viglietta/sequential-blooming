import Blooming.EmitPlanePerturb
import Blooming.Calibration

namespace Bloom.Plan.EmitPlane.Correct
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_le dyadic_pos)
noncomputable section
local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

abbrev Settings := Knob → ℚ
def Admissible (s : Settings) := ∀ i, |(s i:ℝ)| * (grid:ℝ) ≤ 1000000
def arg (s : Settings) (x : Point) := Sum.elim x (fun i => (s i:ℝ))
def value (s : Settings) (x : Point) (f : Ex) := Expr.eval realRoot (arg s x) f
def update (s : Settings) (x : Point) (j : Param) := value s x (step j)
def readings (s : Settings) (x : Point) : Point
  | .u => value s x height
  | .y => value s x excess
  | .h => value s x velocity

theorem update_eq (s : Settings) (x : Point) : update s x = adjust (readings s) x := by
  funext i
  change x i - (_ / ((1000000000000:Int):ℝ)) = _
  rw [Int.cast_ofNat]
  rfl

variable {s : Settings} (h : Admissible s)
include h

theorem fit {x : Point} {b : Param → Box} (hx : Brackets b x) :
    Brackets (extra b) (arg s x) := by
  rintro (i|i)
  · exact hx i
  have a := h i
  rw [← abs_of_pos scale_pos,← abs_mul,abs_le] at a
  simpa [arg,extra,Box.Holds] using a

theorem origin (i : Param) : |update s center i - T center i| ≤ rad/10 := by
  have u := small (Expr.sound realRoot (fit h middle) (shift i)) (midpoint i)
  have v := small (Expr.sound realRoot middle (err i)) (old_midpoint i)
  change |center i - Expr.eval realRoot (arg s center) (shift i)
    - (center i - Expr.eval realRoot center (err i))| ≤ rad/10
  rw [sub_sub_sub_cancel_left]
  norm_num [rad,grid] at u v ⊢
  apply (abs_sub _ _).trans
  linarith only [u,v]

theorem single {x y : Point} (hx : x ∈ region) (hy : y ∈ region)
    (i : Param) (same : ∀ j, j ≠ i → x j = y j) (j : Param) :
    |(update s x-T x) j-(update s y-T y) j| ≤ |x i-y i|/50 := by
  have k := slopes i j
  have l := old_slopes i j
  have eq : ∀ a, a ≠ Sum.inl i → arg s x a = arg s y a := by
    rintro (a|a) ne
    · exact same a fun w => ne (congrArg Sum.inl w)
    rfl
  obtain ⟨d,u,e⟩ := Expr.divided (step j) (b:=extra bounds) (x:=arg s x)
    (y:=arg s y) (fit h hx) (fit h hy) eq ((Bool.and_eq_true _ _ |>.mp k).1)
  obtain ⟨f,v,w⟩ := Expr.divided (improve j) (b:=bounds) (x:=x) (y:=y)
    hx hy same ((Bool.and_eq_true _ _ |>.mp l).1)
  have a := small u k
  have b := small v l
  have bound : |d-f| ≤ 1/50 := by
    norm_num [grid] at a b
    linarith only [a,b,abs_sub d f]
  simp only [Pi.sub_apply,update,value,Tangent.T]
  rw [sub_sub_sub_comm,e,w]
  change |d * (x i-y i) - f * (x i-y i)| ≤ _
  rw [← sub_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right bound (abs_nonneg (x i-y i))]

theorem change : SmallChange (update s) := by
  constructor
  · apply (dist_pi_le_iff (by have := rad_bounds.1; positivity)).mpr
    intro i
    rw [Real.dist_eq]
    exact origin h i
  intro x hx y hy
  let a : Point := fun i => if i = .u then y i else x i
  let b : Point := fun i => if i = .h then x i else y i
  have ha : a ∈ region := by
    intro i;unfold a;split
    · exact hy i
    · exact hx i
  have hb : b ∈ region := by
    intro i;unfold b;split
    · exact hx i
    · exact hy i
  have dn := dist_nonneg (x:=x) (y:=y)
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  rw [Real.dist_eq]
  have c (i : Param) : |x i-y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  have p := single h hx ha .u (by intro i e;cases i <;> first | rfl | contradiction) j
  have q := single h ha hb .y (by intro i e;cases i <;> first | rfl | contradiction) j
  have r := single h hb hy .h (by intro i e;cases i <;> first | rfl | contradiction) j
  change _ ≤ |x .u-y .u|/50 at p
  change _ ≤ |x .y-y .y|/50 at q
  change _ ≤ |x .h-y .h|/50 at r
  apply (abs_sub_le _ ((update s a-T a) j) _).trans
  linarith only [p,q,r,c .u,c .y,c .h,dn,abs_sub_le
    ((update s a-T a) j) ((update s b-T b) j) ((update s y-T y) j)]

theorem solve_real : ∃! x, x ∈ region ∧ readings s x = 0 := by
  simp only [← adjust_iff (readings s),← update_eq]
  exact (change h).unique

end
end Bloom.Plan.EmitPlane.Correct

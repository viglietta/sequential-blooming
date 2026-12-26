import Blooming.EmitPlaneEvaluator
import Blooming.EmitPlaneSupport

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

def round (m : ℕ) (z : ℚ) := floorSqrt (z*z) m
def next (m : ℕ) (x : RPoint) : RPoint := fun i => round m (approx m x (improve i))
def start : RPoint := fun i => ((centerTick i:ℚ)*10^18)/(grid:ℚ)
def iterate (m : ℕ) : ℕ → RPoint
  | 0 => start
  | k+1 => next m (iterate m k)

theorem start_center : cast start = center := by
  funext i
  simp [start,cast,center]

theorem round_error (m : ℕ) (z : ℚ) (a : ℝ) (h : 0 ≤ a) :
    |(round m z:ℝ)-a| ≤ dyadic m + |(z:ℝ)-a| := by
  have k : 0 ≤ ((z*z:ℚ):ℝ) := by rw [Rat.cast_mul]; exact mul_self_nonneg _
  obtain ⟨_,r,t⟩ := root_error _ m k
  rw [Rat.cast_mul,Real.sqrt_mul_self_eq_abs] at r t
  apply (abs_sub_le _ |(z:ℝ)| _).trans
  apply add_le_add
  · rw [round,abs_of_nonpos (sub_nonpos.mpr r)]
    linarith only [t]
  simpa only [abs_of_nonneg h] using abs_abs_sub_abs_le_abs_sub (z:ℝ) a

theorem T_inside {x : Point} (h : x ∈ region) : T x ∈ region :=
  (within _).mpr (by linarith only [unperturbed.inner h,rad_bounds.1])

theorem lag (i : Param) : ∃ d : ℕ, ∀ p ≥ d, ∀ m : ℕ, ∀ x : InBox,
    |(next (m+p) x.1 i:ℝ)-T (cast x.1) i| ≤ rad * dyadic (m+2) := by
  obtain ⟨C,h,d,a⟩ := approx_accurate (improve i) ((Bool.and_eq_true ..).mp
    (secant_check .u i)).1
  have q := rad_bounds.1
  have z : 0 < 1+C := by linarith only [h]
  obtain ⟨l,r⟩ := eventually_small (show 0 < rad/4/(1+C) by positivity)
  refine ⟨max d l,fun p u m x => ?_⟩
  have t := range (T_inside x.2) i
  have f := round_error (m+p) (approx (m+p) x.1 (improve i)) _ t.1.le
  have g := (a (m+p) (by omega) x).2
  apply f.trans
  apply (add_le_add_right g _).trans
  have b := (le_div_iff₀ z).mp (r p (by omega))
  have w : dyadic (m+p) = dyadic m * dyadic p := by
    rw [dyadic,dyadic,dyadic,pow_add]
    ring
  have y : dyadic (m+2) = dyadic m / 4 := by
    rw [dyadic,dyadic,pow_add]
    ring
  rw [w,y]
  linarith only [mul_le_mul_of_nonneg_left b (dyadic_pos m).le]

local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

def AccurateStep (d : ℕ) :=
  ∀ m : ℕ, ∀ x : RPoint, cast x ∈ region →
    dist (cast (next (m+d) x)) (T (cast x)) ≤ rad * dyadic (m+2)

theorem rate : ∃ d, AccurateStep d := by
  choose r h using lag
  refine ⟨max (r .u) (max (r .y) (r .h)),fun m x u => ?_⟩
  apply (dist_pi_le_iff (mul_nonneg rad_bounds.1.le (dyadic_pos _).le)).mpr
  intro i
  rw [Real.dist_eq]
  exact h i _ (by cases i <;> omega) m ⟨x,u⟩

end
end Bloom.Plan.EmitPlane.Reference

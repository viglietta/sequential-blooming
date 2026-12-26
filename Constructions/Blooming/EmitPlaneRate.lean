import Blooming.EmitPlaneSample

namespace Bloom.Plan.EmitPlane.Correct
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
open Reference (RPoint cast Accurate range start round round_error start_center
  pad packet width round_size write read)
noncomputable section

def next (s : Settings) (m : ℕ) (x : RPoint) : RPoint :=
  fun i => round m (approx m (rational s x) (step i))
def iterate (s : Settings) (m : ℕ) : ℕ → RPoint
  | 0 => start
  | k+1 => next s m (iterate s m k)

theorem update_inside {s : Settings} (h : Admissible s) {x : Point} (u : x ∈ region) :
    update s x ∈ region :=
  (within _).mpr (by linarith only [(change h).inner u,rad_bounds.1])

theorem lag (i : Param) : ∃ d : ℕ, ∀ p ≥ d, ∀ m : ℕ, ∀ x : Sample,
    |(next x.settings (m+p) x.point i:ℝ)-update x.settings (cast x.point) i| ≤ rad * dyadic (m+2) := by
  obtain ⟨C,h,d,a⟩ := approx_accurate (step i) ((Bool.and_eq_true ..).mp
    (slopes .u i)).1
  have q := rad_bounds.1
  have z : 0 < 1+C := by linarith only [h]
  obtain ⟨l,r⟩ := Reference.eventually_small (show 0 < rad/4/(1+C) by positivity)
  refine ⟨max d l,fun p u m x => ?_⟩
  have t := range (update_inside x.valid x.bounded) i
  have f := round_error (m+p) (approx (m+p) (rational x.settings x.point) (step i)) _ t.1.le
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
  ∀ m : ℕ, ∀ s, Admissible s → ∀ x : RPoint, cast x ∈ region →
    dist (cast (next s (m+d) x)) (update s (cast x)) ≤ rad * dyadic (m+2)

theorem rate : ∃ d, AccurateStep d := by
  choose r h using lag
  refine ⟨max (r .u) (max (r .y) (r .h)),fun m s h₀ x u => ?_⟩
  apply (dist_pi_le_iff (mul_nonneg rad_bounds.1.le (dyadic_pos _).le)).mpr
  intro i
  rw [Real.dist_eq]
  exact h i _ (by cases i <;> omega) m ⟨s,x,h₀,u⟩

end
end Bloom.Plan.EmitPlane.Correct

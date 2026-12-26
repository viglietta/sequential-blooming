import Blooming.EmitPlaneIterate

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)
variable {d : ℕ} (r : AccurateStep d)
include r

theorem error (m k : ℕ) {a : Point} (ha : a ∈ region) (fix : T a = a) :
    cast (iterate (m+d) k) ∈ region ∧
    dist (cast (iterate (m+d) k)) a ≤ rad * dyadic k + 2 * (rad * dyadic (m+2)) := by
  have q := rad_bounds.1
  induction k with
  | zero =>
    rw [iterate,start_center,dist_comm,show dyadic 0 = 1 by simp [dyadic],mul_one]
    exact ⟨inside_center,le_add_of_le_of_nonneg ((within a).mp ha)
      (by have := dyadic_pos (m+2); positivity)⟩
  | succ k ih =>
    let x := iterate (m+d) k
    have err := r m x ih.1
    have rate := unperturbed.half ih.1 ha
    rw [fix] at rate
    rw [iterate]
    constructor
    · apply (within _).mpr
      have tiny : dyadic (m+2) = dyadic m/4 := by
        rw [dyadic,dyadic,pow_add]
        ring
      rw [tiny] at err
      linarith only [dist_triangle (cast (next (m+d) x)) (T (cast x)) center,
        err,unperturbed.inner ih.1,q,mul_le_of_le_one_right q.le (dyadic_le m)]
    have s : dyadic (k+1) = dyadic k / 2 := by
      rw [dyadic,dyadic,pow_succ,div_div]
    rw [s]
    linarith only [dist_triangle (cast (next (m+d) x)) (T (cast x)) a,err,rate,ih.2]

theorem inside (m k : ℕ) : cast (iterate (m+d) k) ∈ region := by
  obtain ⟨a,⟨u,v⟩,_⟩ := reference_root
  exact (error r m k u ((fixed_iff _).mpr v)).1

theorem accuracy (m : ℕ) {a : Point} (ha : a ∈ region) (z : Tangent.Zero a) :
    dist (cast (iterate (m+d) (m+1))) a ≤ rad * dyadic m := by
  have h := (error r m (m+1) ha ((fixed_iff _).mpr z)).2
  have s : dyadic (m+1) = dyadic m / 2 := by rw [dyadic,dyadic,pow_succ,div_div]
  have t : dyadic (m+2) = dyadic m / 4 := by rw [dyadic,dyadic,pow_add];ring
  rw [s,t] at h
  linarith only [h]

end
end Bloom.Plan.EmitPlane.Reference

import Blooming.EmitPlaneRate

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

local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)
variable {d : ℕ} (r : AccurateStep d)
variable {s : Settings} (hs : Admissible s)
include r hs

theorem error (m k : ℕ) {a : Point} (ha : a ∈ region) (fix : update s a = a) :
    cast (iterate s (m+d) k) ∈ region ∧
    dist (cast (iterate s (m+d) k)) a ≤ rad * dyadic k + 2 * (rad * dyadic (m+2)) := by
  have q := rad_bounds.1
  induction k with
  | zero =>
    rw [iterate,start_center,dist_comm,show dyadic 0 = 1 by simp [dyadic],mul_one]
    exact ⟨inside_center,le_add_of_le_of_nonneg ((within a).mp ha)
      (by have := dyadic_pos (m+2); positivity)⟩
  | succ k ih =>
    let x := iterate s (m+d) k
    have err := r m s hs x ih.1
    have rate := (change hs).half ih.1 ha
    rw [fix] at rate
    rw [iterate]
    constructor
    · apply (within _).mpr
      have tiny : dyadic (m+2) = dyadic m/4 := by
        rw [dyadic,dyadic,pow_add]
        ring
      rw [tiny] at err
      linarith only [dist_triangle (cast (next s (m+d) x)) (update s (cast x)) center,
        err,(change hs).inner ih.1,q,mul_le_of_le_one_right q.le (dyadic_le m)]
    have hsuc : dyadic (k+1) = dyadic k / 2 := by
      rw [dyadic,dyadic,pow_succ,div_div]
    rw [hsuc]
    linarith only [dist_triangle (cast (next s (m+d) x)) (update s (cast x)) a,err,rate,ih.2]

theorem inside (m k : ℕ) : cast (iterate s (m+d) k) ∈ region := by
  obtain ⟨a,⟨u,v⟩,_⟩ := (change hs).unique
  exact (error r hs m k u v).1

theorem accuracy (m : ℕ) {a : Point} (ha : a ∈ region) (z : update s a = a) :
    dist (cast (iterate s (m+d) (m+1))) a ≤ rad * dyadic m := by
  have h := (error r hs m (m+1) ha z).2
  have s : dyadic (m+1) = dyadic m / 2 := by rw [dyadic,dyadic,pow_succ,div_div]
  have t : dyadic (m+2) = dyadic m / 4 := by rw [dyadic,dyadic,pow_add];ring
  rw [s,t] at h
  linarith only [h]

theorem tape_size (m k : ℕ) :
    (packet (m+d) (iterate s (m+d) k)).length ≤ width (m+d) := by
  cases k with
  | zero =>
    simp only [iterate,width,packet,pairWords_length,rep,List.length_replicate]
    omega
  | succ k =>
    have g (i) := range (inside r hs m (k+1)) i
    have z (i) : (ratWord (iterate s (m+d) (k+1) i)).length ≤ 3*(m+d)+11 :=
      round_size _ _ (g i).1 (g i).2
    have u := z .u
    have y := z .y
    have h := z .h
    simp only [width,packet,pairWords_length,rep,List.length_replicate]
    omega

theorem pad_size (m k : ℕ) :
    (pad (m+d) (iterate s (m+d) k)).length = 2*width (m+d)+1 := by
  have z := tape_size r hs m k
  rw [pad,pairWords_length,rep,List.length_replicate]
  omega

end
end Bloom.Plan.EmitPlane.Correct

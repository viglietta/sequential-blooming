import Blooming.ScaleRoot

namespace Bloom.Cert.Ref.Tangent
open Bloom.Scale
noncomputable section
local instance : Fintype Param :=
  Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

theorem rad_bounds : 0 < rad ∧ rad ≤ 1 := by norm_num [rad,grid]

structure SmallChange (S : Point → Point) : Prop where
  start : dist (S center) (T center) ≤ rad/10
  slope : ∀ x ∈ region, ∀ y ∈ region, dist (S x-T x) (S y-T y) ≤ dist x y/5

theorem unperturbed : SmallChange T := by
  constructor
  · rw [dist_self];linarith [rad_bounds.1]
  · intro x _ y _
    simp only [sub_self,dist_self]
    exact div_nonneg dist_nonneg (by norm_num)

variable {S : Point → Point}
theorem SmallChange.half (h : SmallChange S) {x y : Point} (a : x ∈ region) (b : y ∈ region) :
    dist (S x) (S y) ≤ dist x y/2 := by
  have p := h.slope x a y b
  have q := contract a b
  have w : S x - S y = (S x-T x-(S y-T y))+(T x-T y) := by
    rw [sub_sub_sub_comm,sub_add_cancel]
  rw [dist_eq_norm] at p q ⊢
  rw [w]
  linarith only [p,q,norm_add_le (S x-T x-(S y-T y)) (T x-T y)]

theorem inside_center : center ∈ region :=
  (within center).mpr (by rw [dist_self];exact rad_bounds.1.le)

theorem SmallChange.inner (h : SmallChange S) {x : Point} (a : x ∈ region) :
    dist (S x) center ≤ 7*rad/10 := by
  linarith only [dist_triangle (S x) (S center) center,
    dist_triangle (S center) (T center) center,h.half a inside_center,h.start,
    center_close,(within x).mp a]

theorem SmallChange.unique (h : SmallChange S) : ∃! x, x ∈ region ∧ S x = x := by
  have cmp : IsCompact region := by
    let I (i : Param) := Set.Icc (((bounds i).lo:ℝ)/grid) (((bounds i).hi:ℝ)/grid)
    have e : region = {x : Point | ∀ i, x i ∈ I i} := by
      ext x
      change (∀ i, (bounds i).Holds (x i * (grid:ℝ))) ↔ ∀ i, x i ∈ I i
      simp [Box.Holds,I,div_le_iff₀ scale_pos,le_div_iff₀ scale_pos]
    rw [e]
    exact isCompact_pi_infinite fun _ => isCompact_Icc
  refine compact_fixed inside_center cmp (fun x a => (within _).mpr ?_) ?_
  · linarith only [h.inner a,rad_bounds.1]
  · intro x y a b
    linarith only [h.half a b,dist_nonneg (x:=x) (y:=y)]

def iteration (F : Point → Point) : ℕ → Point
  | 0 => center
  | k+1 => F (iteration F k)

theorem SmallChange.iterate (h : SmallChange S) {F : Point → Point} {η : ℝ}
    (small : η ≤ rad/4) (eval : ∀ x ∈ region, dist (F x) (S x) ≤ η)
    {a : Point} (ha : a ∈ region) (fix : S a = a) (k : ℕ) :
    iteration F k ∈ region ∧ dist (iteration F k) a ≤ rad * dyadic k + 2*η := by
  induction k with
  | zero =>
    refine ⟨inside_center,?_⟩
    rw [iteration,dist_comm,dyadic,pow_zero,div_one,mul_one]
    exact le_add_of_le_of_nonneg ((within a).mp ha)
      (mul_nonneg (by norm_num) (dist_nonneg.trans (eval a ha)))
  | succ k ih =>
    let x := iteration F k
    rw [iteration]
    have err := eval x ih.1
    have rate := h.half ih.1 ha
    rw [fix] at rate
    constructor
    · apply (within _).mpr
      linarith only [dist_triangle (F x) (S x) center,err,h.inner ih.1,small,rad_bounds.1]
    · have e : dyadic (k+1) = dyadic k / 2 := by
        rw [dyadic,dyadic,pow_succ,div_div]
      rw [e]
      linarith only [dist_triangle (F x) (S x) a,err,rate,ih.2]

theorem budget (h : SmallChange S) (b : ℕ) {F : Point → Point}
    (eval : ∀ x ∈ region, dist (F x) (S x) ≤ rad*dyadic (b+2)) :
    ∃ a, a ∈ region ∧ S a = a ∧ dist (iteration F (b+1)) a ≤ rad*dyadic b := by
  obtain ⟨a,⟨ha,eq⟩,_⟩ := h.unique
  have u : dyadic (b+1) = dyadic b/2 := by
    rw [dyadic,dyadic,pow_succ,div_div]
  have v : dyadic (b+2) = dyadic b/4 := by
    rw [dyadic,dyadic,pow_add,div_div]
    norm_num
  have lo : dyadic b ≤ 1 := by
    rw [dyadic]
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have small : rad*dyadic (b+2) ≤ rad/4 := by
    rw [v];linarith [mul_le_of_le_one_right rad_bounds.1.le lo]
  have z := (h.iterate small eval ha eq (b+1)).2
  refine ⟨a,ha,eq,?_⟩
  rw [u,v] at z
  linarith only [z]

end
end Bloom.Cert.Ref.Tangent

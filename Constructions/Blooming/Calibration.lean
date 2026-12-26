import Blooming.Inexact

namespace Bloom.Cert.Ref.Tangent
noncomputable section
open Bloom.Scale

local instance : Fintype Param :=
  Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

def mix (p : Point) (i : Param) : ℝ :=
  ((weights i).1 * p .u + (weights i).2.1 * p .y + (weights i).2.2 * p .h)/1000000000000

theorem mix_diff (p q : Point) : mix (p-q) = mix p - mix q := by
  funext i
  simp only [mix,Pi.sub_apply]
  ring

theorem mix_zero : mix 0 = 0 := by funext i; simp [mix]

theorem at_coord {a : ℝ} {p : Point} (h : ‖p‖ ≤ a) (i : Param) :
    -a ≤ p i ∧ p i ≤ a := by
  rw [← abs_le, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm p i).trans h

theorem mix_small (p : Point) : ‖mix p‖ ≤ ‖p‖/100 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have a := at_coord (le_refl ‖p‖) .u
  have b := at_coord (le_refl ‖p‖) .y
  have c := at_coord (le_refl ‖p‖) .h
  cases i <;> norm_num [Real.norm_eq_abs,abs_le,mix,weights] <;>
    constructor <;> linarith [norm_nonneg p]

theorem mix_large (p : Point) : ‖p‖ ≤ 2000*‖mix p‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  generalize he : ‖mix p‖ = e
  have a := at_coord he.le .u
  have b := at_coord he.le .y
  have c := at_coord he.le .h
  norm_num [mix,weights] at a b c
  rw [Real.norm_eq_abs,abs_le]
  cases i <;> constructor <;> linarith only [a,b,c]

theorem mix_injective : Function.Injective mix := by
  intro p q h
  have v := mix_large (p-q)
  rw [mix_diff,h,sub_self,norm_zero,mul_zero] at v
  exact sub_eq_zero.mp (norm_le_zero_iff.mp v)

theorem improve_eq (p : Point) : T p = p - mix (limiting p) := by
  funext i
  change p i - (_ / ((1000000000000:Int):ℝ)) = _
  rw [Int.cast_ofNat]
  rfl

def adjust (Φ : Point → Point) (p : Point) := p - mix (Φ p)

theorem adjust_iff (Φ : Point → Point) (p : Point) : adjust Φ p = p ↔ Φ p = 0 := by
  rw [adjust, sub_eq_self, ← mix_zero, mix_injective.eq_iff, mix_zero]

theorem shift (Φ : Point → Point) (p : Point) :
    adjust Φ p - T p = mix (limiting p - Φ p) := by
  rw [improve_eq, adjust, mix_diff, sub_sub_sub_cancel_left]

structure Nearby (Φ : Point → Point) : Prop where
  drift : ‖limiting center - Φ center‖ ≤ 10*rad
  slope : ∀ x ∈ region, ∀ y ∈ region,
    ‖(limiting x - Φ x) - (limiting y - Φ y)‖ ≤ 20 * ‖x-y‖

variable {Φ : Point → Point}

theorem Nearby.contracts (h : Nearby Φ) : SmallChange (adjust Φ) := by
  constructor
  · rw [dist_eq_norm, shift]
    exact (mix_small _).trans (by linarith only [h.drift])
  · intro x hx y hy
    rw [shift, shift, dist_eq_norm, ← mix_diff, dist_eq_norm]
    exact (mix_small _).trans (by linarith only [h.slope x hx y hy])

theorem Nearby.root (h : Nearby Φ) : ∃! x, x ∈ region ∧ Φ x = 0 := by
  simp only [← adjust_iff Φ]
  exact h.contracts.unique

theorem Nearby.two_sided (h : Nearby Φ) {x y : Point} (a : x ∈ region) (b : y ∈ region) :
    50 * ‖x-y‖ ≤ ‖Φ x - Φ y‖ ∧ ‖Φ x - Φ y‖ ≤ 3000 * ‖x-y‖ := by
  have d := h.contracts.half a b
  rw [dist_eq_norm, dist_eq_norm] at d
  have p : x-y = (adjust Φ x-adjust Φ y)+mix (Φ x-Φ y) := by
    rw [mix_diff,adjust,adjust,sub_sub_sub_comm,sub_add_cancel]
  have q := norm_add_le (adjust Φ x-adjust Φ y) (mix (Φ x-Φ y))
  rw [← p] at q
  have v := norm_sub_le (x-y) (adjust Φ x-adjust Φ y)
  rw [sub_eq_iff_eq_add'.mpr p] at v
  constructor
  · linarith only [mix_small (Φ x-Φ y), d, q]
  · linarith only [mix_large (Φ x-Φ y), d, v]

theorem prescribe (r : Point) (hr : ‖r‖ ≤ 10*rad) :
    ∃! x, Brackets bounds x ∧ limiting x = r := by
  have h : Nearby (fun p => limiting p-r) := by
    constructor
    · rw [sub_sub_cancel]; exact hr
    · intro x _ y _
      rw [sub_sub_cancel,sub_sub_cancel,sub_self,norm_zero]
      positivity
  simpa only [region, Set.mem_ofPred_eq, sub_eq_zero] using h.root

theorem Nearby.approximate (h : Nearby Φ) (b : ℕ) {F : Point → Point}
    (eval : ∀ x ∈ region, dist (F x) (adjust Φ x) ≤ rad*dyadic (b+2)) :
    ∃ a, a ∈ region ∧ Φ a = 0 ∧ iteration F (b+1) ∈ region ∧
      dist (iteration F (b+1)) a ≤ rad*dyadic b ∧
      ‖Φ (iteration F (b+1))‖ ≤ 3000 * (rad*dyadic b) := by
  obtain ⟨a,ha,fix,approx⟩ := budget h.contracts b eval
  have small : rad * dyadic (b+2) ≤ rad/4 := by
    have l : dyadic b ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have u : dyadic (b+2) = dyadic b/4 := by
      rw [dyadic,dyadic,pow_add,div_div]
      norm_num
    rw [u]; linarith only [mul_le_of_le_one_right rad_bounds.1.le l]
  have inBox := (h.contracts.iterate small eval ha fix (b+1)).1
  have z := (adjust_iff Φ a).mp fix
  have upper := (h.two_sided inBox ha).2
  rw [z,sub_zero,← dist_eq_norm] at upper
  exact ⟨a,ha,z,inBox,approx,upper.trans (by gcongr)⟩

end
end Bloom.Cert.Ref.Tangent

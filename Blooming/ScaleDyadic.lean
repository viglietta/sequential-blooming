import Blooming.ScaleBasic
import Blooming.CircuitSize

namespace Bloom.Scale
open MachineGraph
noncomputable section

def dyadic (e : ℕ) : ℝ := 1 / (2:ℝ)^e

theorem dyadic_pos (e : ℕ) : 0 < dyadic e := by unfold dyadic; positivity

theorem dyadic_le (e : ℕ) : dyadic e ≤ 1 := by
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

theorem arbitrarily_small {a : ℝ} (h : 0 < a) : ∃ d, dyadic d < a := by
  obtain ⟨d,g⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1:ℝ)/2 < 1)
  exact ⟨d,by simpa [dyadic,div_pow] using g⟩

theorem admissible_iff (B d e : ℕ) :
    (B:ℝ)^2*dyadic e ≤ dyadic d ↔ 2^d*B^2 ≤ 2^e := by
  unfold dyadic
  rw [← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_comm]
  norm_cast

theorem precision_step {B d e : ℕ} (b : 1 ≤ B) (ok : 2^d*B^2 ≤ 2^e) :
    ∃ j ≤ e, Small B (dyadic d) (dyadic j) ∧
      dyadic d / (2*(B:ℝ)^2) < dyadic j ∧
      ∀ i, (B:ℝ)^2*dyadic i ≤ dyadic d → dyadic i ≤ dyadic j := by
  have ex : ∃ i : ℕ, 2^d*B^2 ≤ 2^i := ⟨e,ok⟩
  let j := Nat.find ex
  have g : 2^j < 2*(2^d*B^2) := by
    by_cases u : j = 0
    · have h : 0 < 2^d*B^2 := by positivity
      rw [u,pow_zero]
      omega
    · have l : j-1 < Nat.find ex := by change j-1 < j; omega
      have r := Nat.find_min ex l
      change ¬ 2^d*B^2 ≤ 2^(j-1) at r
      rw [show j = (j-1)+1 by omega,pow_succ]
      omega
  refine ⟨j,Nat.find_min' ex ok,
    ⟨by exact_mod_cast b,dyadic_le _,dyadic_pos _,(admissible_iff ..).mpr (Nat.find_spec ex)⟩,?_,?_⟩
  · have gg : (2:ℝ)^j < 2*(2^d*(B:ℝ)^2) := by exact_mod_cast g
    have p : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    unfold dyadic
    field_simp
    linarith
  · intro i h
    have le : j ≤ i := Nat.find_min' ex ((admissible_iff ..).mp h)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) le)

theorem terminal_budget {m : ℕ} {A : Type} (t : Logic.Test m A) : 1 ≤ scaleBudget t := by
  unfold scaleBudget
  exact Nat.succ_le_of_lt (by positivity)

theorem circuit_step {m : ℕ} (p : Digits.Expr m) (i j : Fin m) (d : ℕ) :
    let t := p.test i j
    let B := scaleBudget t
    ∃ e ≤ d + 80 + 14*Logic.N t, Small B (dyadic d) (dyadic e) ∧
      dyadic d / (2*(B:ℝ)^2) < dyadic e ∧
      ∀ a, (B:ℝ)^2*dyadic a ≤ dyadic d → dyadic a ≤ dyadic e :=
  precision_step (terminal_budget _) (precision p i j d)

end
end Bloom.Scale

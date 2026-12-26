import Blooming.ScaleDyadic
import Blooming.ScaleCorrection

namespace Bloom.Scale
noncomputable section
variable {E : Type} [NormedAddCommGroup E]
  {f Φ J D : E → E} {x : E} {B C R τ S t c : ℝ}

def coefficient (C : ℝ) := 25*C^9 + 3*C

structure Enough (C R τ c : ℝ) : Prop where
  room : 2*C^2*c^2 ≤ R
  step : 5*C^4*c^2 ≤ 1
  total : coefficient C * c^2 ≤ τ

theorem choose_constant (h : 1 ≤ C) (r : 0 < R) (p : 0 < τ) :
    ∃ d, Enough C R τ (dyadic d) := by
  have a : 0 < C := by linarith
  have b : 0 < coefficient C := by unfold coefficient; positivity
  obtain ⟨d,e⟩ := arbitrarily_small (a := min (R/(2*C^2))
    (min (1/(5*C^4)) (τ/coefficient C))) (by positivity)
  have l := (pow_le_pow_of_le_one (dyadic_pos d).le (dyadic_le d)
    (by decide : 1 ≤ 2))
  rw [pow_one] at l
  obtain ⟨u,v⟩ := le_min_iff.mp (l.trans e.le)
  obtain ⟨w,z⟩ := le_min_iff.mp v
  exact ⟨d,⟨by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp u,
    by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp w,
    by rw [mul_comm]; exact (le_div_iff₀ b).mp z⟩⟩

theorem calibrate (small : Small B c t) (a : Enough C R τ c)
    (h : Model f Φ J D x C R (nu B t)) :
    let y := correction Φ D x
    let z := correction Φ D y
    ‖y-x‖ ≤ C^2*nu B t ∧ ‖z-x‖ ≤ 2*C^2*nu B t ∧
      ‖Φ y‖ ≤ 5*C^5*(nu B t)^2 ∧ ‖Φ z‖ ≤ 25*C^9*err B t := by
  have u := (mul_le_mul_of_nonneg_left small.nu_limit
    (by positivity : 0 ≤ 2*C^2)).trans a.room
  have v := (mul_le_mul_of_nonneg_left small.nu_limit
    (by positivity : 0 ≤ 5*C^4)).trans a.step
  simpa only [cube] using h.twice u v

theorem charge (small : Small B c t) (a : Enough C R τ c)
    (h : Model f Φ J D x C R (nu B t)) (s : S ≤ B) {u v w : E}
    (frame : ‖u‖ ≤ C * offset t) (drift : ‖v‖ ≤ C * (sigma S t * nu B t))
    (edge : ‖w‖ ≤ C * (B * eps t * nu B t)) :
    ‖Φ (correction Φ D (correction Φ D x)) + u + v + w‖ ≤ τ * eps t := by
  have cp : 0 < C := by linarith [h.bound]
  obtain ⟨p,q,r,d⟩ := small.products s
  have l := q.le.trans r
  have r1 := frame.trans (mul_le_mul_of_nonneg_left d cp.le)
  have r2 := drift.trans (mul_le_mul_of_nonneg_left (p.trans l) cp.le)
  have r3 := edge.trans (mul_le_mul_of_nonneg_left l cp.le)
  have z := (calibrate small a h).2.2.2
  let y := Φ (correction Φ D (correction Φ D x))
  calc
    ‖y + u + v + w‖ ≤ ‖y‖ + ‖u‖ + ‖v‖ + ‖w‖ := by
      apply (norm_add_le _ _).trans
      apply add_le_add_left
      apply (norm_add_le _ _).trans
      exact add_le_add_left (norm_add_le _ _) _
    _ ≤ coefficient C * err B t := by
      unfold coefficient y
      linarith
    _ ≤ coefficient C * (c^2 * eps t) :=
      mul_le_mul_of_nonneg_left small.error_limit (by unfold coefficient; positivity)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right a.total (by unfold eps; positivity)

theorem uniform (h : 1 ≤ C) (r : 0 < R) (p : 0 < τ) :
    ∃ d, ∀ B t S, Small B (dyadic d) t → S ≤ B →
      ∀ (f Φ J D : E → E) (x : E), Model f Φ J D x C R (nu B t) →
      ∀ u v w : E, ‖u‖ ≤ C * offset t → ‖v‖ ≤ C * (sigma S t * nu B t) →
        ‖w‖ ≤ C * (B * eps t * nu B t) →
        ‖Φ (correction Φ D (correction Φ D x)) + u + v + w‖ ≤ τ * eps t := by
  obtain ⟨d,g⟩ := choose_constant h r p
  exact ⟨d,fun _ _ _ a s _ _ _ _ _ b _ _ _ => charge a g b s⟩

end
end Bloom.Scale

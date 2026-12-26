import Blooming.Rotation
import Blooming.ScaleImports

namespace Bloom.Scale
noncomputable section
variable {E : Type} [NormedAddCommGroup E]

structure Model (f Φ J D : E → E) (x : E) (C R v : ℝ) : Prop where
  bound : 1 ≤ C
  root : f x = 0
  inverse : ∀ u, J (-D u) = -u
  size : ∀ u, ‖D u‖ ≤ C * ‖u‖
  drift : ‖Φ x - f x‖ ≤ C*v
  slope : ∀ a b, ‖a-x‖ ≤ R → ‖b-x‖ ≤ R →
    ‖f b - f a - J (b-a)‖ ≤ C*(‖a-x‖+‖b-x‖)*‖b-a‖
  perturb : ∀ a b, ‖a-x‖ ≤ R → ‖b-x‖ ≤ R →
    ‖(Φ b - f b) - (Φ a - f a)‖ ≤ C*v*‖b-a‖

def correction (Φ D : E → E) (x : E) := x - D (Φ x)

namespace Model
variable {f Φ J D : E → E} {x : E} {C R v : ℝ}
  (h : Model f Φ J D x C R v)
include h

theorem residual (a : E) (ha : ‖a-x‖ ≤ R) (hb : ‖correction Φ D a-x‖ ≤ R) :
    ‖Φ (correction Φ D a)‖ ≤
      (C*(‖a-x‖+‖correction Φ D a-x‖)+C*v) * (C*‖Φ a‖) := by
  let b := correction Φ D a
  have r : b-a = -D (Φ a) := by unfold b correction; abel
  have q : Φ b = (f b - f a - J (b-a)) + ((Φ b - f b) - (Φ a - f a)) := by
    rw [r,h.inverse]
    abel
  have c0 : 0 < C := by linarith [h.bound]
  have cv : 0 ≤ C*v := (norm_nonneg _).trans h.drift
  calc
    ‖Φ b‖ ≤ C*(‖a-x‖+‖b-x‖)*‖b-a‖ + C*v*‖b-a‖ := by
      rw [q]
      exact (norm_add_le _ _).trans (add_le_add (h.slope a b ha hb) (h.perturb a b ha hb))
    _ = (C*(‖a-x‖+‖b-x‖)+C*v)*‖D (Φ a)‖ := by
      rw [r,norm_neg,add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.size _) (add_nonneg (by positivity) cv)

theorem decrease (room : 2*C^2*v ≤ R) (a : E) (ha : ‖a-x‖ ≤ 2*C^2*v)
    (hb : ‖correction Φ D a-x‖ ≤ 2*C^2*v) :
    ‖Φ (correction Φ D a)‖ ≤ 5*C^4*v*‖Φ a‖ := by
  have c0 : 0 < C := by linarith [h.bound]
  have cv : 0 ≤ C*v := (norm_nonneg _).trans h.drift
  have bound : C*v ≤ C^2*(C*v) :=
    le_mul_of_one_le_left cv (one_le_pow₀ h.bound)
  apply (h.residual a (ha.trans room) (hb.trans room)).trans
  calc
    _ ≤ (C*(2*C^2*v+2*C^2*v)+C^2*(C*v))*(C*‖Φ a‖) := by gcongr
    _ = _ := by ring

theorem twice (room : 2*C^2*v ≤ R) (small : 5*C^4*v ≤ 1) :
    let a := correction Φ D x
    let b := correction Φ D a
    ‖a-x‖ ≤ C^2*v ∧ ‖b-x‖ ≤ 2*C^2*v ∧
      ‖Φ a‖ ≤ 5*C^5*v^2 ∧ ‖Φ b‖ ≤ 25*C^9*v^3 := by
  intro a b
  have c0 : 0 < C := by linarith [h.bound]
  have start := h.drift
  rw [h.root,sub_zero] at start
  have vp : 0 ≤ v := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans start) c0
  have dist (y : E) : ‖correction Φ D y - y‖ ≤ C*‖Φ y‖ := by
    rw [show correction Φ D y - y = -D (Φ y) by unfold correction; abel, norm_neg]
    exact h.size _
  have first : ‖a-x‖ ≤ C^2*v :=
    (dist x).trans ((mul_le_mul_of_nonneg_left start c0.le).trans (by apply le_of_eq; ring))
  have first' : ‖a-x‖ ≤ 2*C^2*v := by linarith [norm_nonneg (a-x)]
  have dec : ‖Φ a‖ ≤ 5*C^4*v*‖Φ x‖ :=
    h.decrease room x (by rw [sub_self,norm_zero]; positivity) first'
  have ok := (dec.trans (mul_le_of_le_one_left (norm_nonneg _) small)).trans start
  have second : ‖b-a‖ ≤ C^2*v :=
    (dist a).trans ((mul_le_mul_of_nonneg_left ok c0.le).trans (by apply le_of_eq; ring))
  have both : ‖b-x‖ ≤ 2*C^2*v := by
    have z := norm_add_le (b-a) (a-x)
    rw [sub_add_sub_cancel] at z
    linarith
  have linear : ‖Φ a‖ ≤ 5*C^5*v^2 :=
    dec.trans ((mul_le_mul_of_nonneg_left start (by positivity : 0 ≤ 5*C^4*v)).trans
      (by apply le_of_eq; ring))
  exact ⟨first,both,linear,(h.decrease room a first' both).trans
    ((mul_le_mul_of_nonneg_left linear (by positivity : 0 ≤ 5*C^4*v)).trans
      (by apply le_of_eq; ring))⟩

end Model
end
end Bloom.Scale

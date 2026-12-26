import Blooming.Rotation
import Blooming.ScaleImports

namespace Bloom.Scale
noncomputable section

def kappa (t : ℝ) := t^3
def eps (t : ℝ) := t^4
def offset (t : ℝ) := t^6
def halfTangent (M t : ℝ) := 3*M*eps t/4000
def sigma (S t : ℝ) := eps t * S
def nu (B t : ℝ) := B*t^2
def err (B t : ℝ) := B^3*t^6

structure Small (B c t : ℝ) : Prop where
  big : 1 ≤ B
  unit : c ≤ 1
  pos : 0 < t
  scale : B^2*t ≤ c

variable {B c t S D : ℝ}

theorem cube (B t : ℝ) : (nu B t)^3 = err B t := by unfold nu err; ring

namespace Small
variable (h : Small B c t)
include h

theorem budget : 0 < B := by linarith [h.big]
theorem positive : 0 < c := lt_of_lt_of_le
  (mul_pos (pow_pos h.budget 2) h.pos) h.scale

theorem Bt : B*t ≤ c := by
  have b := h.big
  exact (mul_le_mul_of_nonneg_right (by nlinarith : B ≤ B^2) h.pos.le).trans h.scale

theorem tiny : t ≤ c := by
  have g := mul_le_mul_of_nonneg_right h.big h.pos.le
  linarith [h.Bt]

theorem small_nu : nu B t ≤ c^2/B^3 := by
  rw [le_div_iff₀ (pow_pos h.budget 3),nu]
  have g := pow_le_pow_left₀ (mul_nonneg (sq_nonneg B) h.pos.le) h.scale 2
  convert g using 1; ring

theorem nu_limit : nu B t ≤ c^2 := by
  unfold nu
  rw [pow_two,mul_left_comm,pow_two]
  exact mul_le_mul h.tiny h.Bt (mul_nonneg h.budget.le h.pos.le) h.positive.le

theorem error_ratio : err B t / eps t ≤ c^2 / B := by
  have g := pow_le_pow_left₀ (mul_nonneg (sq_nonneg B) h.pos.le) h.scale 2
  have b := h.budget
  have p := h.pos
  unfold err eps
  rw [div_le_div_iff₀ (by positivity) b]
  convert mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ t^4) using 1; ring

theorem error_limit : err B t ≤ c^2*eps t := by
  have b := h.budget
  have g := h.error_ratio.trans (div_le_self (sq_nonneg c) h.big)
  exact (div_le_iff₀ (pow_pos h.pos 4)).mp g

theorem spacing (s : S ≤ B) (d : D ≤ B) (ds : 0 ≤ D) :
    sigma S t / kappa t ≤ B*t ∧ sigma S t / kappa t * D ≤ c := by
  have a : sigma S t / kappa t ≤ B*t := by
    rw [div_le_iff₀ (show 0 < kappa t from pow_pos h.pos 3)]
    unfold sigma eps kappa
    convert mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ t^4) using 1; ring
  have b := mul_le_mul a d ds (mul_nonneg h.budget.le h.pos.le)
  exact ⟨a,b.trans (by convert h.scale using 1; ring)⟩

theorem tilt (s : S ≤ B) (hs : 0 ≤ S) :
    (kappa t + sigma S t)^2 ≤ 4*offset t := by
  have p := h.pos
  have g := mul_le_mul_of_nonneg_right ((h.spacing s (D:=B) le_rfl h.budget.le).1.trans
    (h.Bt.trans h.unit)) (pow_pos p 3).le
  change sigma S t / kappa t * kappa t ≤ 1*kappa t at g
  rw [div_mul_cancel₀ _ (show kappa t ≠ 0 from (pow_pos p 3).ne'),one_mul] at g
  have a : 0 ≤ kappa t + sigma S t := by unfold sigma kappa eps; positivity
  convert pow_le_pow_left₀ a (by linarith : kappa t + sigma S t ≤ 2*kappa t) 2 using 1
  unfold offset kappa
  ring

theorem square : B^2*(eps t)^2 ≤ err B t := by
  have p := h.pos
  have b := h.big
  have u := h.tiny.trans h.unit
  have e : t^2 ≤ B := (pow_le_one₀ p.le u).trans b
  unfold err eps
  convert mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ B^2*t^6) using 1 <;> ring

theorem products (s : S ≤ B) :
    sigma S t * nu B t ≤ B*eps t*nu B t ∧
    B*eps t*nu B t = B^2*offset t ∧ B^2*offset t ≤ err B t ∧ offset t ≤ err B t := by
  have p := h.pos
  have b := h.budget
  have g := h.big
  unfold sigma nu eps err offset
  refine ⟨?_,by ring,?_,?_⟩
  · rw [mul_comm (t^4) S]
    gcongr
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g (by decide)) (by positivity)
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ g)

end Small
end
end Bloom.Scale

import Blooming.AngularSmallSensePins
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}
open Spatial PhysicalLock
variable {h : Fine c L} {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}
  {mode : Reading.Phase} {q g : ℝ} {w : Bits v}

open Set

def travel (c : ℚ) (v : Fixed) := cap v * eps (τ c v)
def numerator (a b u : ℝ) := u*(a+u*b)

theorem Fine.travel_nu (h : Fine c L) (v : Fixed) :
    travel c v ≤ nu (cap v) (τ c v) :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (h.tiny v).pos.le
    ((h.tiny v).tiny.trans (h.tiny v).unit) (by decide : 2 ≤ 4)) (h.tiny v).budget.le

theorem Fine.travel_lt (h : Fine c L) (v : Fixed) :
    L * travel c v ≤ 1/1000000 :=
  (mul_le_mul_of_nonneg_left (h.travel_nu v) (by linarith only [h.large])).trans (h.capped v)

theorem Fine.travel_pos (h : Fine c L) (v : Fixed) :
    0 < travel c v := mul_pos (h.tiny v).budget (rates h.pos v).positive

structure Arc (_h : Fine c L) (v : Fixed) (q g : ℝ → ℝ) (span speed : ℝ) where
  u : ℝ → ℝ
  a : ℝ
  b : ℝ
  j : ℝ
  k : ℝ
  length : span ≤ u 1
  bounds : ∀ w ∈ Icc (0:ℝ) 1, 0 ≤ u w ∧ u w ≤ travel c v
  fast : speed+1 ≤ a
  moderate : -L ≤ b
  velocity : -(L * nu (cap v) (τ c v)) ≤ j
  curvature : -L ≤ k
  first : ∀ w ∈ Icc (0:ℝ) 1, q w = numerator a b (u w) / (1+(u w)^2)
  second : ∀ w ∈ Icc (0:ℝ) 1, g w = numerator j k (u w) / (1+(u w)^2)

variable {q' g' : ℝ → ℝ} {H speed : ℝ}

theorem Arc.distance (a : Arc h v q' g' H speed) (lo : 0 ≤ speed)
    (up : speed ≤ 850) : speed * H ≤ q' 1 := by
  have e : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨p,w⟩ := a.bounds 1 e
  have t : L * a.u 1 ≤ 1/1000000 :=
    (mul_le_mul_of_nonneg_left w (by linarith only [h.large])).trans (h.travel_lt v)
  have y : a.u 1 ≤ 1/1000000 := (le_mul_of_one_le_left p h.large).trans t
  have l : a.u 1^2 ≤ a.u 1 := by nlinarith only [p,y]
  have r : speed * (1+a.u 1^2) ≤ a.a + a.u 1*a.b := by
    linarith only [t,y,l,a.fast,mul_le_mul_of_nonneg_right up (sq_nonneg (a.u 1)),
      mul_le_mul_of_nonneg_left a.moderate p]
  apply (mul_le_mul_of_nonneg_left a.length lo).trans
  rw [a.first _ e,le_div_iff₀ (by positivity),numerator]
  linarith only [mul_le_mul_of_nonneg_left r p]

theorem Arc.loss (a : Arc h v q' g' H speed) {w : ℝ} (e : w ∈ Icc (0:ℝ) 1) :
    -(2*fault c v L) ≤ g' w := by
  obtain ⟨p,t⟩ := a.bounds w e
  have lp : 0 ≤ L := by linarith only [h.large]
  have up := mul_le_mul_of_nonneg_left (t.trans (h.travel_nu v)) lp
  have b : -(2*(L*nu (cap v) (τ c v))) ≤ a.j + a.u w * a.k := by
    linarith only [a.velocity,mul_le_mul_of_nonneg_left a.curvature p,up]
  have u : 0 ≤ L*nu (cap v) (τ c v) := (mul_nonneg lp p).trans up
  have z := h.product v
  change L * travel c v * _ ≤ _ at z
  have n : 0 ≤ fault c v L :=
    le_trans (by rw [mul_right_comm]; exact mul_nonneg u (h.travel_pos v).le) z
  rw [a.second w e,le_div_iff₀ (by positivity),numerator]
  linarith only [mul_le_mul_of_nonneg_left b p,mul_le_mul_of_nonneg_right t u,z,
    mul_nonneg n (sq_nonneg (a.u w))]

end
end Bloom.Angular.Sense

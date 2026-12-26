import Blooming.AngularSmallSenseRates
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}

abbrev cap (v : Fixed) := (MachineGraph.scaleBudget (register v):ℝ)
abbrev τ (c : ℚ) (v : Fixed) := (step c v:ℝ)
abbrev fault (c : ℚ) (v : Fixed) (L : ℝ) := L * err (cap v) (τ c v)

structure Fine (c : ℚ) (L : ℝ) : Prop where
  pos : 0 < c
  large : 1 ≤ L
  bound : L * (c:ℝ) ≤ 1/1000000

namespace Fine
variable (h : Fine c L)
include h
theorem limit : c ≤ 1/4096 := by
  have a : 0 < (c:ℝ) := by exact_mod_cast h.pos
  have e : (c:ℝ) ≤ 1/4096 := by
    linarith only [h.bound,mul_le_mul_of_nonneg_right h.large a.le]
  apply (Rat.cast_le (K:=ℝ)).mp
  simpa using e

theorem tiny (v : Fixed) : Small (cap v) c (τ c v) :=
  Instrument.small h.pos (h.limit.trans (by norm_num)) v

theorem factor : L * (c:ℝ)^2 ≤ 1/1000000 := by
  have a : (c:ℝ) ≤ 1 := by exact_mod_cast (h.limit.trans (by norm_num) : c ≤ 1)
  have b : 0 < (c:ℝ) := by exact_mod_cast h.pos
  have k := mul_le_mul_of_nonneg_right h.bound b.le
  linarith only [a,k]

theorem tight (v : Fixed) : fault c v L ≤ eps (τ c v) / 1000000 := by
  have u := mul_le_mul_of_nonneg_left (h.tiny v).error_limit (by linarith only [h.large] : 0 ≤ L)
  have k := mul_le_mul_of_nonneg_right h.factor (pow_nonneg (h.tiny v).pos.le 4)
  change _ * eps (τ c v) ≤ _ * eps (τ c v) at k
  unfold fault
  linarith only [u,k]

theorem capped (v : Fixed) : L * nu (cap v) (τ c v) ≤ 1/1000000 :=
  (mul_le_mul_of_nonneg_left (h.tiny v).nu_limit (by linarith only [h.large])).trans h.factor

theorem linear (v : Fixed) : L * (τ c v)^2 ≤ 1/1000000 := by
  have g : (τ c v)^2 ≤ nu (cap v) (τ c v) :=
    le_mul_of_one_le_left (sq_nonneg _) (h.tiny v).big
  exact (mul_le_mul_of_nonneg_left g (by linarith only [h.large])).trans (h.capped v)

theorem lock (v : Fixed) : fault c v L ≤ kappa (τ c v) := by
  have g := (h.tiny v).tiny.trans (h.tiny v).unit
  have j := pow_le_pow_of_le_one (h.tiny v).pos.le g (by decide : 3 ≤ 4)
  apply (h.tight v).trans
  unfold kappa eps
  linarith only [j,pow_nonneg (h.tiny v).pos.le 3]

theorem product (v : Fixed) :
    L * (cap v * eps (τ c v)) * nu (cap v) (τ c v) ≤ fault c v L := by
  rw [mul_assoc]
  have p := (h.tiny v).products (le_refl (cap v))
  exact mul_le_mul_of_nonneg_left (p.2.1.le.trans p.2.2.1) (by linarith only [h.large])

end Fine

end
end Bloom.Angular.Sense

import Blooming.ReadingTip

namespace Bloom.Reading
noncomputable section
open Logic

variable {m : ℕ} {A : Type} {t : Test m A} {r : Rates}

theorem stopping (t : Test m A) : stopMark t = (t.T:ℝ)+1/8 := by
  unfold stopMark Um; push_cast; ring

theorem leaving (t : Test m A) :
    exitMark t = (t.T:ℝ) - 6/5*(M t:ℝ) - (K t:ℝ) - 1/8 := by
  unfold exitMark Ue M; push_cast; ring

def InRange (t : Test m A) (u : ℝ) :=
  -1.21*(M t:ℝ) ≤ u ∧ u ≤ 0.01*(M t:ℝ)

theorem work_range (h : Bounds t) {b : State m A} (ok : Ordinary t b) : InRange t (upper t b) := by
  have z : -121*(8*(M t:ℝ)) ≤ 100*(high t b:ℝ) ∧ 100*(high t b:ℝ) ≤ 8*(M t:ℝ) := by
    exact_mod_cast U_range h b ok
  unfold InRange upper
  constructor <;> linarith

theorem mix_range {u v s : ℝ} (a : InRange t u) (b : InRange t v) (l : 0 ≤ s) (p : s ≤ 1) :
    InRange t (mix s u v) := by
  have m := sub_nonneg.mpr p
  unfold InRange mix
  constructor
  · linarith [mul_le_mul_of_nonneg_left a.1 m,mul_le_mul_of_nonneg_left b.1 l]
  · linarith [mul_le_mul_of_nonneg_left a.2 m,mul_le_mul_of_nonneg_left b.2 l]

theorem dominant (h : Bounds t) : 100*((K t:ℝ)+1) < (M t:ℝ) := by exact_mod_cast big h

theorem raw_range (h : Bounds t) (r : Rates) {u : ℝ} (ok : InRange t u) :
    let d := (r.ks-r.kd)*(u-exitMark t)-r.ks*(stopMark t-exitMark t);
    -2.75*(M t:ℝ) < d ∧ d < -1*(M t:ℝ) := by
  have t0 : 0 ≤ (t.T:ℝ) := by positivity
  have k : 0 ≤ (K t:ℝ) := by positivity
  have lim : (t.T:ℝ) ≤ (K t:ℝ) := by exact_mod_cast h.limit
  have g := dominant h
  have a := r.kd_lo
  have b := r.kd_hi
  have c := r.ks_lo
  have d := r.ks_hi
  have m0 : 0 ≤ (M t:ℝ) := by linarith
  have delta : 0 ≤ r.ks-r.kd := by linarith
  have max : r.ks-r.kd ≤ 1.25 := by linarith
  have l : (t.T:ℝ)-u ≤ 1.21*(M t:ℝ)+(K t:ℝ) := by linarith [ok.1]
  have z : u-(t.T:ℝ) ≤ 0.01*(M t:ℝ) := by linarith [ok.2]
  have p := mul_le_mul_of_nonneg_left l delta
  have q := mul_le_mul_of_nonneg_left z delta
  have e := mul_le_mul_of_nonneg_right max m0
  have k' := mul_le_mul_of_nonneg_right max k
  rw [leaving,stopping]
  constructor
  · linarith [mul_le_mul_of_nonneg_right b m0,mul_le_mul_of_nonneg_right b k]
  · linarith [mul_le_mul_of_nonneg_right a m0,mul_le_mul_of_nonneg_right a k]

theorem Tip.band (h : Bounds t) {u q g : ℝ} (a : Tip t r u q g) (ok : InRange t u) :
    -0.60*(M t:ℝ)*r.ε < q ∧ q < -0.20*(M t:ℝ)*r.ε := by
  have bigM := dominant h
  have m : 100 < (M t:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) (K t)]
  have l := mul_lt_mul_of_pos_right (raw_range h r ok).1 r.positive
  have u' := mul_lt_mul_of_pos_right (raw_range h r ok).2 r.positive
  have w := abs_le.mp a.lateral
  unfold span at w
  have c : 0 < r.c₀ := by linarith [r.c_lo]
  have p : 0 < (M t:ℝ)*r.ε := mul_pos (by linarith) r.positive
  have z := mul_lt_mul_of_pos_right m r.positive
  constructor <;> apply lt_of_mul_lt_mul_left _ c.le
  · linarith [mul_le_mul_of_nonneg_right r.c_lo p.le]
  · linarith [mul_le_mul_of_nonneg_right r.c_hi p.le]

theorem Tip.negative (h : Bounds t) {b : State m A} {q g : ℝ}
    (a : Tip t r (upper t b) q g) (ok : Ordinary t b) : q < 0 := by
  have m : 0 < (M t:ℝ) := by linarith [dominant h,Nat.cast_nonneg (α:=ℝ) (K t)]
  exact (a.band h (work_range h ok)).2.trans (by linarith [mul_pos m r.positive])

end
end Bloom.Reading

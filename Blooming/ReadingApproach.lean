import Blooming.ReadingPassage
import Blooming.ReadingBand

namespace Bloom.Reading
noncomputable section
open Logic Set
variable {m : ℕ} {A : Type} (t : Test m A) (r : Rates)

structure Approach (b : State m A) where
  q : ℝ → ℝ
  g : ℝ → ℝ
  C : ℝ → ℝ
  cq : Continuous q
  cg : Continuous g
  cc : Continuous C
  start : q 0 < 0
  safe : ∀ s ∈ Icc (0:ℝ) 1, q s < 0 → g s + C s*q s ≤ 0
  drift : ∀ s ∈ Icc (0:ℝ) 1, q s = 0 → g 1-r.ε/1000 ≤ g s
  stop : Observation t r .entry b (q 1)
  actual : stop.g = g 1

variable {t r} {b : State m A}

theorem Approach.negative (d : Approach t r b) : d.q 1 < 0 := by
  apply lt_of_not_ge
  intro blocked
  have last := d.stop.tip
  have p : 0 < r.kd := by linarith [r.kd_lo]
  have l : r.kd < r.ks := by linarith [r.ks_lo,r.kd_hi]
  have c := mul_nonneg (show 0 ≤ r.c₀ by linarith [r.c_lo]) blocked
  have e := last.direct
  rw [d.actual] at e
  have funds :
      (r.ks-r.kd)*(2*(r.ε/1000)) + r.kd*(r.ε/1000) < r.kd*(r.ks*span t r) := by
    have f := mul_le_mul_of_nonneg_right r.kd_lo
      (show 0 ≤ span t r by linarith [span_lower t r,r.positive])
    have g : 2*(r.ε/1000) < r.kd*span t r := by linarith [span_lower t r,r.positive]
    linarith [mul_lt_mul_of_pos_left g (p.trans l),mul_pos p r.positive]
  have hit (s : ℝ) (u : s ∈ Icc (0:ℝ) 1) (h : d.q s = 0) :
      0 < d.g s + d.C s*d.q s := by
    rw [h,mul_zero,add_zero]
    apply Stop.separation (q:=0) (c:=r.c₀)
      (x:=r.ε*(upper t b-exitMark t)) p l funds _ _ rfl
    · linarith [(abs_le.mp last.lateral).2]
    · linarith [d.drift s u h,(abs_le.mp e).1]
  obtain ⟨s,u,f,z⟩ := Stop.penetration isPreconnected_Icc d.cq
    (d.cg.add (d.cc.mul d.cq)) hit (by simp) (by simp) d.start blocked
  exact z.not_ge (d.safe s u f)

theorem Approach.decode (d : Approach t r b) (h : Bounds t) : Entry t b :=
  d.stop.decode h (.inl rfl) d.negative

end
end Bloom.Reading

import Blooming.ReadingSign
import Blooming.Barrier

namespace Bloom.Reading
noncomputable section
open Logic Set

structure Rates where
  ε : ℝ
  kd : ℝ
  ks : ℝ
  c₀ : ℝ
  positive : 0 < ε
  kd_lo : 0.93 ≤ kd
  kd_hi : kd ≤ 0.94
  ks_lo : 2.17 ≤ ks
  ks_hi : ks ≤ 2.18
  c_lo : 4.74 ≤ c₀
  c_hi : c₀ ≤ 4.75

variable {m : ℕ} {A : Type} (t : Test m A) (r : Rates)

def stopMark := (Um t:ℝ)/8
def exitMark := (Ue t:ℝ)/8
def span := r.ε*(stopMark t-exitMark t)
def upper (b : State m A) := (high t b:ℝ)/8

structure Tip (u q g : ℝ) : Prop where
  direct : |g - r.kd*(r.ε*(u-exitMark t))| ≤ r.ε/1000
  lateral :
    |r.c₀*q - ((r.ks-r.kd)*(r.ε*(u-exitMark t)) - r.ks*span t r)| ≤ r.ε/1000

variable {t r} {q g c : ℝ} {b : State m A}

theorem stop_top : (ideal t .ordinary b).top = stopMark t - upper t b := by
  simp [ideal,hi,fraction,stopMark,upper,sub_div]
theorem exit_top : (ideal t .exit b).top = exitMark t - upper t b := by
  simp [ideal,hi,fraction,exitMark,upper,sub_div]

theorem Tip.sense (a : Tip t r (upper t b) q g)
    (drift : |(c-r.c₀)*q| ≤ r.ε/1000) :
    Reads (ideal t .ordinary b).top (-(g+c*q)) := by
  have ep := r.positive
  have hp := mul_le_mul_of_nonneg_right r.ks_lo ep.le
  refine ⟨r.ks*r.ε,by nlinarith,?_⟩
  rw [stop_top,abs_le]
  have h := abs_le.mp a.lateral
  unfold span at h
  constructor <;> linarith [abs_le.mp drift,abs_le.mp a.direct]

theorem exit_sense (r : Rates)
    (hit : |g - r.kd*(r.ε*(upper t b-exitMark t))| ≤ r.ε/1000) :
    Reads (ideal t .exit b).top (-g) := by
  have ep := r.positive
  have hp := mul_le_mul_of_nonneg_right r.kd_lo ep.le
  refine ⟨r.kd*r.ε,by nlinarith,?_⟩
  rw [exit_top,abs_le]
  constructor <;> linarith [abs_le.mp hit]

theorem span_lower (t : Test m A) (r : Rates) : r.ε/4 ≤ span t r := by
  have v : 0 ≤ (fifth t:ℝ) := by unfold fifth Logic.sq; push_cast; positivity
  have k : 0 ≤ (K t:ℝ) := by positivity
  have g : 1/4 ≤ stopMark t - exitMark t := by
    unfold stopMark exitMark Um Ue
    push_cast
    linarith
  unfold span
  linarith [mul_le_mul_of_nonneg_left g r.positive.le]

theorem budget (t : Test m A) (r : Rates) :
    (r.ks-r.kd)*(r.ε/1000)+r.kd*(r.ε/1000) < r.kd*(r.ks*span t r) := by
  have e := r.positive
  have s : 0 < r.ks := by linarith [r.ks_lo]
  have b := span_lower t r
  have f := mul_le_mul_of_nonneg_right r.kd_lo (show 0 ≤ span t r by linarith)
  have w : r.ε/1000 < r.kd*span t r := by linarith
  linarith [mul_lt_mul_of_pos_left w s]

theorem no_bypass {q g C U : ℝ → ℝ}
    (cq : Continuous q) (cg : Continuous g) (cc : Continuous C)
    (model : ∀ s ∈ Icc (0:ℝ) 1, Tip t r (U s) (q s) (g s))
    (safe : ∀ s ∈ Icc (0:ℝ) 1, q s < 0 → g s + C s*q s ≤ 0)
    (old : q 0 < 0) : ∀ s ∈ Icc (0:ℝ) 1, q s < 0 := by
  apply Stop.no_bypass (x:=fun s => r.ε*(U s-exitMark t)) (c:=r.c₀)
    cq cg cc _ _ (budget t r) _ _ safe old
  · linarith [r.kd_lo]
  · linarith [r.ks_lo,r.kd_hi]
  · intro s h
    linarith [(abs_le.mp (model s h).lateral).2]
  · intro s h
    linarith [(abs_le.mp (model s h).direct).1]

end
end Bloom.Reading

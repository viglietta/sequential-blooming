import Blooming.AngularSmallSenseScale
import Blooming.ScaleReadings
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}

private theorem distance {x y : ℝ} (u : |x| ≤ B/4) (a : |y| ≤ B/4) (r : Reading.Rates) :
    |r.ε * (x-y)| ≤ B*r.ε/2 := by
  rw [abs_mul,abs_of_pos r.positive]
  have g := (abs_sub x y).trans (add_le_add u a)
  linarith only [mul_le_mul_of_nonneg_left g r.positive.le]

theorem q_bound {r : Reading.Rates} {q g : ℝ} (h : Bounds t)
    (a : Reading.Tip t r (Reading.upper t b) q g) :
    |q| ≤ (MachineGraph.scaleBudget t:ℝ) * r.ε := by
  let B := (MachineGraph.scaleBudget t:ℝ)
  have m : 1 ≤ B := by unfold B;exact_mod_cast terminal_budget t
  have w : r.ε ≤ B*r.ε := le_mul_of_one_le_left r.positive.le m
  obtain ⟨_,_,i,j⟩ := threshold_range t h
  have k := (readings t b h).2.1
  have d : |r.ε * (Reading.upper t b - Reading.exitMark t)| ≤ B*r.ε/2 := distance k j r
  have e : |Reading.span t r| ≤ B*r.ε/2 := distance i j r
  have p : |r.ks-r.kd| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [r.ks_lo,r.ks_hi,r.kd_lo,r.kd_hi]
  have l : |r.ks| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith only [r.ks_lo,r.ks_hi]
  have j₁ := mul_le_mul p d (abs_nonneg _) (by norm_num)
  have j₂ := mul_le_mul l e (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at j₁ j₂
  have g₁ := abs_le.mp j₁
  have g₂ := abs_le.mp j₂
  have l₁ : 0 < r.c₀ := by linarith only [r.c_lo]
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ l₁ <;>
    linarith only [g₁,g₂,abs_le.mp a.lateral,r.positive,w,
      mul_le_mul_of_nonneg_right r.c_lo (r.positive.le.trans w)]

theorem drift (h : Fine c L) {b : Bits v} {q g C : ℝ}
    (a : Reading.Tip (register v) (rates h.pos v) (Reading.upper (register v) b) q g)
    (j : |C-(rates h.pos v).c₀| ≤ L * nu (cap v) (τ c v)) :
    |(C-(rates h.pos v).c₀)*q| ≤ (rates h.pos v).ε / 1000 := by
  rw [abs_mul]
  have b := q_bound (graph v).bounds a
  have u := mul_le_mul j b (abs_nonneg _) ((abs_nonneg _).trans j)
  have m := (h.product v).trans (h.tight v)
  change _ ≤ L * _ * (cap v * eps (τ c v)) at u
  change _ ≤ eps (τ c v) / 1000
  linarith only [u,m,show 0 < eps (τ c v) from (rates h.pos v).positive]

end
end Bloom.Angular.Sense

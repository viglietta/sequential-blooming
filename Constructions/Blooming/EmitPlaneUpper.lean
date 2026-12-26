import Blooming.EmitPlaneMoves

namespace Bloom.Angular.Sense.Pass
open Logic Pattern
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Scale Reading
open Spatial (Time)
noncomputable section

variable {v : Fixed} {c : ℚ} {L : ℝ}

variable {f : Factors v} {h : Fine c L}
variable {q g C : ℝ}

private theorem draw {r : Rates} {u : ℝ}
    (a : Tip (register v) r u q g) (p : InRange (register v) u) :
    |q| ≤ cap v * r.ε := by
  have t := a.band (graph v).bounds p
  have e : (M (register v):ℝ) ≤ cap v := by
    unfold cap
    linarith only [(Scale.ranges (register v)).2.2.2.2,Nat.cast_nonneg (α:=ℝ) (K (register v))]
  have b := mul_le_mul_of_nonneg_right e r.positive.le
  rw [abs_le]
  constructor <;> linarith only [b,t,
    mul_nonneg (show 0 ≤ (M (register v):ℝ) by rw [scale_M]; positivity) r.positive.le]

private theorem error {u : ℝ}
    (a : Tip (register v) (rates h.pos v) u q g) (p : InRange (register v) u)
    (j : |C-(rates h.pos v).c₀| ≤ L * nu (cap v) (τ c v)) :
    |(C-(rates h.pos v).c₀)*q| ≤ (rates h.pos v).ε / 1000 := by
  rw [abs_mul]
  have b := draw a p
  have w := mul_le_mul j b (abs_nonneg _) ((abs_nonneg _).trans j)
  have m := (h.product v).trans (h.tight v)
  change _ ≤ L * _ * (cap v * eps (τ c v)) at w
  change _ ≤ eps (τ c v) / 1000
  linarith only [w,m,show 0 < eps (τ c v) from (rates h.pos v).positive]

private theorem top_ok {r : Rates} {u : ℝ}
    (a : Tip (register v) r u q g) (p : 1/8 ≤ stopMark (register v) - u)
    (d : |(C-r.c₀)*q| ≤ r.ε/1000) : g+C*q < 0 := by
  have hp := mul_le_mul_of_nonneg_right r.ks_lo r.positive.le
  have e : Reads (stopMark (register v) - u) (-(g+C*q)) := by
    refine ⟨r.ks*r.ε,by linarith only [hp,r.positive],?_⟩
    have k := abs_le.mp a.lateral
    unfold span at k
    rw [abs_le]
    constructor <;> linarith only [k,abs_le.mp d,abs_le.mp a.direct,hp,r.positive]
  exact neg_pos.mp (e.positive p)

theorem score (a : TipData h v (panel c v) f q g)
    (m : valid c v f)
    (j : |C-(rates h.pos v).c₀| ≤ L * nu (cap v) (τ c v)) :
    47/10 ≤ C ∧ C ≤ 48/10 ∧ g + C*q < 0 := by
  obtain ⟨u,b,p,r⟩ := m.2.2
  have w := abs_le.mp (j.trans (h.capped v))
  exact ⟨by linarith only [w,(rates h.pos v).c_lo],by linarith only [w,(rates h.pos v).c_hi],
    top_ok (a.tip b) r (error (h:=h) (a.tip b) p j)⟩

theorem floor_ok {d m u : ℝ} (h : Fine c L) (v : Fixed)
    (p : m < 0) (a : |m*d - u| ≤ fault c v L)
    (b : eps (τ c v)*(1/8) ≤ u) : d < 0 := by
  have f : 0 < eps (τ c v) := (rates h.pos v).positive
  by_contra! k
  linarith only [abs_le.mp a,h.tight v,f,b,mul_nonpos_of_nonpos_of_nonneg p.le k]
end
end Bloom.Angular.Sense.Pass

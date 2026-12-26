import Blooming.ReadingBand

namespace Bloom.Reading
noncomputable section
open Logic
variable {m : ℕ} {A : Type} {t : Test m A} {r : Rates}

theorem during {x y : State m A} (h : Bounds t) (move : Edit t x y)
    {s q g c L R : ℝ} (ls : 0 ≤ s) (us : s ≤ 1)
    (tip : Tip t r (mix s (upper t x) (upper t y)) q g)
    (drift : |(c-r.c₀)*q| ≤ r.ε/1000)
    (left : |L-r.ε*mix s (ideal t .ordinary x).left (ideal t .ordinary y).left| ≤ r.ε/100)
    (right : |R-r.ε*mix s (ideal t .ordinary x).right (ideal t .ordinary y).right| ≤ r.ε/100) :
    -0.60*(M t:ℝ)*r.ε < q ∧ q < -0.20*(M t:ℝ)*r.ε ∧
      0 < L ∧ 0 < R ∧ g+c*q < 0 := by
  have band := tip.band h (mix_range (work_range h move.1) (work_range h move.2.1) ls us)
  let a : Gaps := ⟨L,R,-(g+c*q)⟩
  have u : ((ideal t .ordinary x).between (ideal t .ordinary y) s).tracks a := by
    refine ⟨⟨r.ε,r.positive,left⟩,⟨r.ε,r.positive,right⟩,?_⟩
    change Reads (mix s (ideal t .ordinary x).top (ideal t .ordinary y).top) (-(g+c*q))
    rw [stop_top,stop_top]
    have ep := r.positive
    have hp := mul_le_mul_of_nonneg_right r.ks_lo ep.le
    refine ⟨r.ks*r.ε,by nlinarith,?_⟩
    have w := abs_le.mp tip.lateral
    have z := abs_le.mp tip.direct
    unfold span mix at w
    unfold mix at z ⊢
    rw [abs_le]
    constructor <;> linarith [abs_le.mp drift]
  have p := flip_strict h move ls us u
  exact ⟨band.1,band.2,p.1,p.2.1,neg_pos.mp p.2.2⟩

end
end Bloom.Reading

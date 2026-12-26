import Blooming.PanelArc
namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

structure Wedge (m a c b : ℝ) : Prop where
  rise : 71/100 ≤ m ∧ m ≤ 1
  left : 45/100 ≤ a ∧ a ≤ 71/100
  side : 50/100 ≤ c ∧ c ≤ 57/100
  right : 80/100 ≤ b ∧ b ≤ 87/100

variable {m a₀ c b : ℝ}

theorem Wedge.factors (w : Wedge m a₀ c b) :
    let j := c*m - a₀*b
    let f := b-c*m/(1+a₀)
    (-29:ℝ)/100 ≤ j ∧ j ≤ 29/100 ∧ 0 ≤ f ∧ f ≤ 68/100 ∧
      0 ≤ (b-a₀)/(1+j) ∧ (b-a₀)/(1+j) ≤ 60/100 := by
  intro j f
  obtain ⟨r,l,s,h⟩ := w
  have p : 35/100 ≤ c*m := by
    linarith only [mul_le_mul s.1 r.1 (by norm_num) (by linarith only [s])]
  have u : c*m ≤ 57/100 := by
    linarith only [mul_le_mul s.2 r.2 (by linarith only [r]) (by norm_num)]
  have y : -29/100 ≤ j := by
    unfold j
    linarith only [p,mul_le_mul l.2 h.2 (by linarith only [h]) (by norm_num)]
  have z : j ≤ 29/100 := by
    unfold j
    linarith only [u,mul_le_mul l.1 h.1 (by norm_num) (by linarith only [l])]
  have g : 0 < 1+j := by linarith
  have t : 0 < 1+a₀ := by linarith
  have q : 19/100 ≤ c*m/(1+a₀) := (le_div_iff₀ t).mpr (by linarith only [p,l])
  have k : c*m/(1+a₀) ≤ 80/100 := (div_le_iff₀ t).mpr (by linarith only [u,l])
  unfold f
  exact ⟨y,z,by linarith only [k,h],by linarith only [q,h],
    div_nonneg (by linarith only [h,l]) g.le,(div_le_iff₀ g).mpr (by linarith only [h,l,y])⟩

end
end Bloom.Spatial.Panel.Strip

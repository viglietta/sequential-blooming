import Blooming.PanelWedge
namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

variable {m α c b : ℝ}

theorem Wedge.sweep (w : Wedge m α c b) {D d N S B : ℝ} (p : 0 ≤ d)
    (r : 68/100*d < N) (l : 99/100*d ≤ D) (h : D ≤ 101/100*d)
    (s : |S| ≤ 69/100*d) (u : S ≤ d/50)
    (e : B = c*D + (b-c*m/(1+α))*N - (c*m-α*b)*S) :
    0 ≤ S*(-b) - (-B)*α ∧
    0 < N + α*S + 2*S*(-b) - ((α + -b)/(1+(c*m-α*b))) * (S + -B) := by
  let j := c*m - α*b
  let f := b - c*m/(1+α)
  let v := (b-α)/(1+j)
  have q : B = c*D + f*N - j*S := e
  have F : -29/100 ≤ j ∧ j ≤ 29/100 ∧ 0 ≤ f ∧ f ≤ 68/100 ∧ 0 ≤ v ∧ v ≤ 60/100 :=
    w.factors
  obtain ⟨j₁,j₂,f₁,f₂,v₁,v₂⟩ := F
  have d0 : 0 ≤ D := by linarith only [l,p]
  have n0 : 0 ≤ N := by linarith only [r,p]
  have z : j*S ≤ 21/100*d := by
    have y := mul_le_mul (show |j| ≤ 29/100 from abs_le.mpr ⟨by linarith only [j₁],j₂⟩) s
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at y
    linarith only [y,le_abs_self (j*S),p]
  have small : b*S ≤ 2/100*d := by
    linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ b by linarith only [w.right]),
      mul_le_mul_of_nonneg_right w.right.2 p,p]
  constructor
  · have gain : 28/100*d ≤ B := by
      linarith only [q,z,mul_le_mul_of_nonneg_right w.side.1 d0,l,p,mul_nonneg f₁ n0]
    have inc := mul_le_mul_of_nonneg_right w.left.1
      (show 0 ≤ B by linarith only [gain,p])
    linarith only [inc,gain,small,p]
  have r₁ : v*(1+j) = b-α :=
    div_mul_cancel₀ _ (by linarith only [j₁] : 1+j ≠ 0)
  have x : 0 < N - v*(c*D+f*N) - b*S := by
    have hi := mul_le_mul_of_nonneg_right v₂ (show 0 ≤ c*D+f*N from
      add_nonneg (mul_nonneg (by linarith only [w.side]) d0) (mul_nonneg f₁ n0))
    linarith only [hi,r,h,p,small,mul_le_mul_of_nonneg_right f₂ n0,
      mul_le_mul_of_nonneg_right w.side.2 d0]
  have t : (α + -b)/(1+(c*m-α*b)) = -v := by
    unfold v j
    ring
  rw [t]
  linarith only [x,congrArg (fun t => t*S) r₁,congrArg (fun t => v*t) q]

end
end Bloom.Spatial.Panel.Strip

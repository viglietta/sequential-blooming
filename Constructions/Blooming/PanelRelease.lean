import Blooming.PanelLift
namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

variable {k m α c b : ℝ}
def capNormal (c b : ℝ) : V := (0,-c,-b)

theorem above_at_release (w : Wedge m α c b) (h : Angle (-k,-m,α))
    (uc : sq (capNormal c b) = 1)
    (adj : 0 < 1 + dot ((-k,-m,α):V) (capNormal c b))
    {x : V} {d : ℝ} (p : 0 ≤ d) (n : 68/100*d < k*x.1 + m*x.2.1)
    (l : 99/100*d ≤ x.2.1) (r : x.2.1 ≤ 101/100*d)
    (s : |x.2.2| ≤ 69/100*d) (u : x.2.2 ≤ d/50) (t : Time) :
    0 < dot up (Spatial.turn (vector (-k,-m,α) (capNormal c b)) t.val
      (Spatial.turn (vector up (-k,-m,α)) 1 x)) := by
  let B := c*x.2.1 + (b-c*m/(1+α))*(k*x.1+m*x.2.1) - (c*m-α*b)*x.2.2
  have q := w.sweep (B:=B) p n l r s u rfl
  obtain ⟨hi,mid,y⟩ := height_data w h x
  have inc : dot up (-k,-m,α) = α := by simp [dot,up]
  have fall : dot up (capNormal c b) = -b := by simp [dot,up,capNormal]
  have j : dot (-k,-m,α) (capNormal c b) = c*m-α*b := by simp [dot,capNormal];ring
  apply release_pos h.unit uc adj _ _ _ t
  · rw [hi]
    have z := mul_le_mul_of_nonneg_left (abs_le.mp s).1
      (show 0 ≤ α by linarith only [w.left])
    linarith only [n,p,z,mul_le_mul_of_nonneg_right w.left.2 p]
  · rw [mid,fall,inc,capNormal,y]
    exact q.1
  rw [hi,mid,fall,inc,j,capNormal,y]
  exact q.2

end
end Bloom.Spatial.Panel.Strip

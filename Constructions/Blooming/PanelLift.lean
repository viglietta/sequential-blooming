import Blooming.PanelWedgeMove
namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

variable {k m α c b : ℝ}

theorem height_data (w : Wedge m α c b) (h : Angle (-k,-m,α)) (x : V) :
    let N := k*x.1 + m*x.2.1
    let y := Spatial.turn (vector up (-k,-m,α)) 1 x
    dot up y = N+α*x.2.2 ∧ dot (-k,-m,α) y = x.2.2 ∧
    dot (0,-c,-b) y = -(c*x.2.1 + (b-c*m/(1+α))*N - (c*m-α*b)*x.2.2) := by
  have u : sq up = 1 := by simp [up,sq,dot]
  have p : 0 < 1 + α := by linarith only [w.left]
  have e : dot up (-k,-m,α) = α := by simp [up,dot]
  have q : 0 < 1 + dot up (-k,-m,α) := by rwa [e]
  intro N y
  have i : dot (-k,-m,α) y = x.2.2 := by
    have a := dot_turn (vector up (-k,-m,α)) 1 up x
    rw [normal u h.unit q] at a
    exact a.trans (by simp [up,dot])
  refine ⟨?_,i,?_⟩
  all_goals
    unfold y N
    rw [full_matrix u h.unit q,e,dot_minus,dot_plus,dot_right,dot_right,dot_plus]
    simp [dot,up]
    field_simp
    ring

end
end Bloom.Spatial.Panel.Strip

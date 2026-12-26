import Blooming.PanelCone
import Blooming.PanelMatrix

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

structure Angle (u : V) : Prop where
  unit : sq u = 1
  edge : -1 ≤ u.1 ∧ u.1 < 0
  side : -1 ≤ u.2.1 ∧ u.2.1 ≤ -(71/100)
  upper : 0 ≤ u.2.2 ∧ u.2.2 ≤ 1

def up : V := (0,0,1)

variable {u : V}
theorem Angle.read (v : Angle u) (x : V) :
    Spatial.turn (vector u up) 1 x =
      let t := (dot u x + x.2.2) / (1 + u.2.2)
      (x.1-t*u.1,x.2.1-t*u.2.1,dot u x) := by
  have p : 0 < 1 + u.2.2 := by linarith only [v.upper]
  have h (w : V) : dot w up = w.2.2 := by simp [dot,up]
  rw [full_matrix v.unit (by simp [up,sq,dot]) (by rw [h];exact p),
    dot_swap up,h,h]
  ext <;> simp [up]
  field_simp
  ring

theorem Angle.first (v : Angle u) : Positive (Spatial.turn (vector u up) 1 up) := by
  rw [v.read]
  have q : dot u up = u.2.2 := by simp [dot,up]
  have p : 0 < 1 + u.2.2 := by linarith only [v.upper]
  rw [q]
  simp only [up,add_comm u.2.2 1,div_self p.ne',one_mul,zero_sub]
  constructor
  · exact neg_pos.mpr v.edge.2
  rw [abs_of_nonneg v.upper.1]
  linarith only [v.edge,v.upper,v.side]

theorem Angle.second (v : Angle u) {δ : ℝ} (lo : 149/100 ≤ δ) (hi : δ ≤ 2) :
    Positive (Spatial.turn (vector u up) 1 (0,1,δ)) := by
  rw [v.read]
  have q : dot u (0,1,δ) = u.2.1 + u.2.2 * δ := by simp [dot]
  rw [q]
  let w := u.2.1 + u.2.2 * δ
  let t := (w+δ)/(1+u.2.2)
  have w₁ : -1 ≤ w := by
    unfold w
    linarith only [v.side,mul_nonneg v.upper.1 (show 0 ≤ δ by linarith)]
  have w₂ : w ≤ 13/10 := by
    unfold w
    linarith only [v.side,mul_le_mul v.upper.2 hi (show 0 ≤ δ by linarith) zero_le_one]
  have p : 0 < t := div_pos (by linarith only [w₁,lo]) (by linarith only [v.upper])
  have r : t ≤ 4 := (div_le_iff₀ (by linarith only [v.upper] : 0 < 1 + u.2.2)).mpr
    (by linarith only [v.upper,hi,w₂])
  change Positive (0-t*u.1,1-t*u.2.1,w)
  constructor
  · exact sub_pos.mpr (mul_neg_of_pos_of_neg p v.edge.2)
  change 0-t*u.1 + 69*|w| ≤ 99*(1-t*u.2.1)
  have b : |w| ≤ 13/10 := abs_le.mpr ⟨by linarith,w₂⟩
  linarith only [b,mul_le_mul_of_nonneg_left v.edge.1 p.le,
    mul_nonpos_of_nonneg_of_nonpos p.le (show u.2.1 ≤ 0 by linarith only [v.side]),r]

end Strip
end
end Bloom.Spatial.Panel

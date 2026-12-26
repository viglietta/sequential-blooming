import Blooming.EnvelopeOrder

namespace Bloom.Mesh
noncomputable section

def IsLine (g : ℝ → ℝ) :=
  ∀ x y t, g (x+t*(y-x)) = g x+t*(g y-g x)

def root (g : ℝ → ℝ) (l u : ℝ) :=
  l+(-g l/(g u-g l))*(u-l)

structure Bracket (g : ℝ → ℝ) (l u : ℝ) : Prop where
  affine : IsLine g
  lo : g l ≤ 0
  hi : 0 < g u
  width : l < u

namespace Bracket
variable {g : ℝ → ℝ} {l u : ℝ} (b : Bracket g l u)
include b

theorem secant (x : ℝ) : g x = g l + (x-l)/(u-l)*(g u-g l) := by
  have v : u-l ≠ 0 := (sub_pos.mpr b.width).ne'
  have e := b.affine l u ((x-l)/(u-l))
  rw [div_mul_cancel₀ _ v,add_sub_cancel] at e
  exact e

theorem mono : StrictMono g := by
  intro x y h
  rw [b.secant x,b.secant y]
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (sub_lt_sub_right h _) (sub_pos.mpr b.width))
    (sub_pos.mpr (b.lo.trans_lt b.hi))) _

theorem zero : g (root g l u) = 0 := by
  have v : g u-g l ≠ 0 := (sub_pos.mpr (b.lo.trans_lt b.hi)).ne'
  rw [root,b.affine,div_mul_cancel₀ _ v,add_neg_cancel]

theorem sign (r : ℝ) : (g r = 0 ↔ r = root g l u) ∧
    (0 ≤ g r ↔ root g l u ≤ r) ∧ (g r ≤ 0 ↔ r ≤ root g l u) := by
  rw [← b.zero,b.mono.injective.eq_iff,b.mono.le_iff_le,b.mono.le_iff_le]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem range : l ≤ root g l u ∧ root g l u < u :=
  ⟨(b.sign l).2.2.mp b.lo,lt_of_not_ge (fun a => b.hi.not_ge ((b.sign u).2.2.mpr a))⟩

theorem gradient (x y : ℝ) : (g y-g x)*(u-l) = (y-x)*(g u-g l) := by
  have v : u-l ≠ 0 := (sub_pos.mpr b.width).ne'
  rw [b.secant x,b.secant y]
  field_simp
  ring

end Bracket
end
end Bloom.Mesh

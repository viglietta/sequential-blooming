import Blooming.PanelRoute
import Blooming.RealizeTail

namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

theorem mag_moved (w : Hinge) (z x : V) (t : ℝ) (h : w.act t z = z) :
    mag (w.act t x) ≤ mag x + 2*mag z := by
  have e : mag (w.act t x - z) = mag (x-z) := by
    conv => lhs; arg 1; rhs; rw [← h]
    rw [Hinge.act,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,
      mag,Spatial.norm (cayley ..)]
    rfl
  have p := mag_add (w.act t x-z) z
  rw [sub_add_cancel,e] at p
  linarith only [p,mag_sub x z]

theorem mag_back (w : Hinge) (z x : V) (t : ℝ) (h : w.act t z = z) :
    mag x ≤ mag (w.act t x) + 2*mag z := by
  have e : mag (w.act t x - z) = mag (x-z) := by
    conv => lhs; arg 1; rhs; rw [← h]
    rw [Hinge.act,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,
      mag,Spatial.norm (cayley ..)]
    rfl
  have p := mag_add (x-z) z
  rw [sub_add_cancel,← e] at p
  linarith only [p,mag_sub (w.act t x) z]

theorem Tube.large {x y : V} (u : Tube x y) (r : 788 ≤ x.1) : 700 < mag y := by
  have v := mag_sq y
  simp only [sq,dot] at v
  have p : y.1 ≤ mag y := by
    nlinarith only [v,mag_nn y,sq_nonneg y.2.1,sq_nonneg y.2.2]
  have q : y.2.1 ≤ mag y := by
    nlinarith only [v,mag_nn y,sq_nonneg y.1,sq_nonneg y.2.2]
  linarith only [p,q,r,(abs_le.mp u.moveR).1,(abs_le.mp u.moveD).1]

abbrev smallFace (n : Nat) := number (n:=n) (label .Z)
abbrev smallHinge (n : Nat) := idx (n:=n) (.inl .Z)

structure Near (d : Solid (n+16)) : Prop where
  panel : ∃ x, d.onFace (base n) x ∧ d.onFace (middle n) x ∧ mag x ≤ 100
  pivot : ∃ x, d.onFace (smallFace n) x ∧ d.onFace (number H) x ∧ mag x ≤ 100
  bounds : ∀ x, d.onFace (smallFace n) x → mag x ≤ 100

end
end Bloom.Spatial.Panel.Strip

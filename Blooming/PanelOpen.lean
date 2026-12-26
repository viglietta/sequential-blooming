import Blooming.PanelRelease
namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

structure OpenSide (a : Strip d) : Prop extends a.Joint where
  slope : 45/100 ≤ a.splitNormal.2.2
  ratio : ∃ c b, a.axes.read (d.plane (wall n)) = capNormal c b ∧
    0 < c ∧ 149/100*c ≤ b ∧ b ≤ 17/10*c

theorem OpenSide.shape (w : a.OpenSide) :
    ∃ c b, a.axes.read (d.plane (wall n)) = capNormal c b ∧
      Wedge (-a.splitNormal.2.1) a.splitNormal.2.2 c b := by
  obtain ⟨c,b,e,p,l,u⟩ := w.ratio
  have q : sq (a.axes.read (d.plane (wall n))) = 1 :=
    (a.axes.scalar _ _).trans (d.unit _)
  rw [e] at q
  simp [sq,capNormal,dot] at q
  have b₀ : 0 ≤ b := by linarith
  have v : 50/100 ≤ c ∧ c ≤ 57/100 := by
    constructor
    · by_contra! y
      nlinarith only [q,mul_self_le_mul_self b₀ u,mul_self_le_mul_self p.le y.le]
    · by_contra! y
      nlinarith only [q,mul_self_le_mul_self (show 0 ≤ 149/100*c by positivity) l,
        mul_self_le_mul_self (by norm_num) y.le]
  have t := w.toJoint.angle
  refine ⟨c,b,e,⟨by linarith only [t.side],by linarith only [t.side]⟩,
    ⟨w.slope,?_⟩,v,?_,?_⟩
  · have unit := t.unit
    simp only [sq,dot] at unit
    nlinarith only [unit,sq_nonneg a.splitNormal.1,
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 71/100)
        (show 71/100 ≤ -a.splitNormal.2.1 by linarith only [t.side])]
  · nlinarith only [q,mul_self_le_mul_self p.le v.2,b₀]
  · nlinarith only [q,mul_self_le_mul_self (by norm_num) v.1]

end
end Bloom.Spatial.Panel.Strip

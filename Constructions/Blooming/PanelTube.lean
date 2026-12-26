import Blooming.PanelJourney

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}
namespace Strip
variable (a : Strip d) (s : Fin (n+16) → Time)

theorem interpolate {p : V} {μ : ℝ} {bs : List Bend} {f : Sheet} (q : Patch p μ bs f) :
    |p.2.2 - L p bs - f.atP p| ≤ Fan.H p bs := by
  induction q with
  | start g h =>
    rw [L,Fan.H,sub_zero,sub_eq_zero.mp h,sub_self,abs_zero]
  | @extend bs b _ path ih =>
    rw [L,Fan.H]
    have e : p.2.2 - (b.r*b.delta p + L p bs) - b.parent.atP p =
        (1-b.r)*b.delta p + (p.2.2 - L p bs - b.child.atP p) := by
      unfold Bend.delta
      ring
    rw [e]
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr b.hi)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ b.lo)

structure Tube (p q : V) : Prop where
  moveR : |q.1-p.1| ≤ p.2.1/100
  moveD : |q.2.1-p.2.1| ≤ p.2.1/100
  moveS : |q.2.2| ≤ 69/100*p.2.1

variable {a}
theorem Local.tube (r : a.Local) {f} {x} (m : member f) (hx : d.onFace f x) :
    ∃ y, place d s f x = place d s (atF 0 (Nat.zero_le n)) y ∧
      Tube (a.axes.read x) (a.axes.read y) := by
  obtain ⟨y,bs,j⟩ := r.journey s m hx
  refine ⟨y,j.same,?_⟩
  rw [j.pos]
  let p := a.axes.read x
  have dep : 149/100 * |p.2.2| ≤ p.2.1 := r.depth _ hx.1
  have hp : 0 ≤ p.2.1 := le_trans (by positivity) dep
  have k : a.μ ≤ a.k / 4096 := a.mass
  have tiny : a.budget ≤ 1/8000 := by
    unfold budget
    linarith only [k,r.small]
  have h : Fan.H p bs ≤ 68/100*p.2.1 := by
    apply j.bound.trans
    change -p.2.2 + a.μ*p.2.1 ≤ _
    linarith only [neg_le_abs p.2.2,dep,mul_le_mul_of_nonneg_right
      (show a.μ ≤ 1/1000 by linarith only [k,r.small]) hp,hp]
  have err : 64*a.budget*Fan.H p bs ≤ p.2.1/100 := by
    linarith only [mul_le_mul_of_nonneg_right tiny (hpos p bs),h,hp]
  obtain ⟨u,v,w,_⟩ := uniform j.patch a.budget_max a.budget_pos j.cost
  refine ⟨u.trans err,v.trans err,?_⟩
  have t : |p.2.2 - L p bs| ≤ Fan.H p bs := by
    simpa [Frame.roof,Sheet.atP] using interpolate j.patch
  change |(run p bs).2.2| ≤ 69/100*p.2.1
  have l : |(run p bs).2.2-p.2.2+L p bs| ≤ p.2.1/100 := w.trans err
  exact abs_le.mpr ⟨by linarith only [abs_le.mp l,abs_le.mp t,h],
      by linarith only [abs_le.mp l,abs_le.mp t,h]⟩

end Strip
end
end Bloom.Spatial.Panel

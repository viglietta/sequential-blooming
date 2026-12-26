import Blooming.PanelLoad
import Blooming.PanelJoint

namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

open Fan
theorem first_order (x : V) (bs : List Bend) : -Fan.H x bs ≤ L x bs := by
  induction bs with
  | nil => simp [Fan.H,L]
  | cons b bs ih =>
    rw [Fan.H,L,neg_add]
    apply add_le_add _ ih
    have q := mul_le_mul_of_nonneg_left (neg_le_abs (b.delta x)) b.lo
    linarith only [q,mul_le_of_le_one_left (abs_nonneg (b.delta x)) b.hi]

theorem Local.roof (b : a.Local) {f} {x} (m : member f) (hx : d.onFace f x) (s : Fin (n+16) → Time) :
    ∃ y, place d s f x = place d s (base n) y ∧ Tube (a.axes.read x) (a.axes.read y) ∧
      (a.axes.read y).2.2 ≤ (a.axes.read x).2.1/50 := by
  obtain ⟨y,r,t⟩ := b.tube s m hx
  refine ⟨y,r,t,?_⟩
  obtain ⟨z,bs,w⟩ := b.journey s m hx
  have l := place_inj _ _ _ (r.symm.trans w.same)
  subst z
  rw [w.pos]
  let p := a.axes.read x
  have dep : 149/100 * |p.2.2| ≤ p.2.1 := b.depth _ hx.1
  have hp : 0 ≤ p.2.1 := le_trans (by positivity) dep
  have k : a.μ ≤ a.k / 4096 := a.mass
  have tiny : a.budget ≤ 1/8000 := by
    unfold budget
    linarith only [k,b.small]
  have h : a.μ*p.2.1 ≤ 1/1000*p.2.1 :=
    mul_le_mul_of_nonneg_right (by linarith only [k,b.small]) hp
  have mass : Fan.H p bs ≤ -p.2.2 + a.μ * p.2.1 := w.bound
  have err : 64*a.budget*Fan.H p bs ≤ p.2.1/100 := by
    linarith only [mul_le_mul_of_nonneg_right tiny (hpos p bs),mass,neg_le_abs p.2.2,dep,h,hp]
  have l : |(run p bs).2.2-p.2.2+L p bs| ≤ p.2.1/100 :=
    (uniform w.patch a.budget_max a.budget_pos w.cost).2.2.1.trans err
  change (run p bs).2.2 ≤ p.2.1/50
  linarith only [(abs_le.mp l).2,first_order p bs,mass,h,hp]

end
end Bloom.Spatial.Panel.Strip

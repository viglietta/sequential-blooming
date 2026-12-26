import Blooming.PanelCone

namespace Bloom.Mesh.Frame
open Spatial
noncomputable section
variable {n : Nat} (f : Frame n)

theorem uniform_roof (p : V) (hr : |p.1| ≤ 15000) (hd : |p.2.1| ≤ 15000)
    (j : Nat) (l : j ≤ n) : -(20000 * f.mass) ≤ (f.roof j).atP p := by
  have e : -(20000 * sumTo f.β j) ≤ (f.roof j).atP p := by
    induction j with
    | zero => simp [Frame.roof,Sheet.atP,sumTo]
    | succ j ih =>
      let i : Fin n := ⟨j,l⟩
      have d : f.D p.1 i ≤ 5000 := by
        rw [f.line]
        have a : p.1 - f.start i ≤ 15000 := by linarith only [(abs_le.mp hr).2,(f.band i).1]
        linarith only [mul_le_mul_of_nonneg_right a
          (show 0 ≤ f.slope i by linarith only [(f.inc i).1]),(f.inc i).2]
      have t : -(20000 : ℝ) ≤ p.2.1 - f.D p.1 i := by linarith only [d,(abs_le.mp hd).1]
      rw [show sumTo f.β (j+1) = _ from increment f.β i,
        show (f.roof (j+1)).atP p = _ from f.step_gap i p]
      linarith only [mul_le_mul_of_nonneg_left t (f.pos i).le,ih (Nat.le_of_succ_le l)]
  linarith only [e,show sumTo f.β j ≤ f.mass from f.mass_mono l]

end
end Bloom.Mesh.Frame

namespace Bloom.Spatial.Panel.Strip
open Pattern
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

open Fan
theorem Local.height_bound (r : a.Local) {f} {x : V} (hx : d.onFace f x) (m : member f)
    (hr : |(a.axes.read x).1| ≤ 15000) (hd : |(a.axes.read x).2.1| ≤ 15000) :
    -(a.axes.read x).2.2 ≤ 16000 * a.k := by
  have h := a.frame.uniform_roof _ hr hd
  have c := a.mass
  rcases m with ⟨j,v,rfl⟩|rfl
  · have l := sub_eq_zero.mp ((a.ordinary j v).tight.mp hx.2)
    linarith only [h j v,l,c,a.pos]
  have l := a.last.tight.mp hx.2
  have u := h n le_rfl
  simp only [Sheet.residual,Sheet.atP,a.endA,a.endB] at l u
  linarith only [l,u,c,a.pos,r.capH,mul_le_mul_of_nonneg_left (abs_le.mp hr).2 a.pos.le]

structure Error (p q : V) (predicted limit : ℝ) : Prop where
  radial : |q.1 - p.1| ≤ limit
  depth : |q.2.1 - p.2.1| ≤ limit
  height : |q.2.2 - predicted| ≤ limit

theorem Local.measure (r : a.Local) {f} {x : V} (hx : d.onFace f x) (m : member f)
    (hr : |(a.axes.read x).1| ≤ 15000) (hd : |(a.axes.read x).2.1| ≤ 15000)
    (s : Fin (n+16) → Time) :
    ∃ y, place d s f x = place d s (base n) y ∧
      Error (a.axes.read x) (a.axes.read y) (a.detected s f (a.axes.read x)) (2200000*a.k^2) := by
  obtain ⟨y,bs,w,e⟩ := r.trace s m hx
  refine ⟨y,w.same,?_⟩
  have b := r.height_bound hx m hr hd
  have c : a.μ ≤ a.k/4096 := a.mass
  have p := a.money
  have h : Fan.H (a.axes.read x) bs ≤ 17000*a.k := by
    linarith only [w.bound,b,mul_le_mul_of_nonneg_left (abs_le.mp hd).2 p,c,a.pos]
  have k : 64*a.budget*Fan.H (a.axes.read x) bs ≤ 2200000*a.k^2 := by
    have z : a.budget ≤ 2*a.k := by unfold budget;linarith only [c,a.pos]
    linarith only [mul_le_mul z h (Fan.hpos ..) (show 0 ≤ 2*a.k by linarith only [a.pos]),
      sq_nonneg a.k]
  obtain ⟨l,u,t,_⟩ := uniform w.patch a.budget_max a.budget_pos w.cost
  rw [w.pos,← e]
  refine ⟨l.trans k,u.trans k,?_⟩
  rw [← sub_add]
  exact t.trans k

end
end Bloom.Spatial.Panel.Strip

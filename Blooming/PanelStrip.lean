import Blooming.PanelRoof
import Blooming.PlanBranch

namespace Bloom.Spatial.Panel
open Pattern Mesh Fan
noncomputable section
variable {n : Nat} {d : Solid (n+16)}

abbrev atF (k : Nat) (h : k ≤ n) := number (F k h)
abbrev gate (n : Nat) := idx (n:=n) (.inl .guard)
abbrev hinge (i : Fin n) := idx (.inr i)

structure Strip (d : Solid (n+16)) where
  tree : d.tree = Pattern.tree n
  axes : Chart
  frame : Mesh.Frame n
  cap : Sheet
  k : ℝ
  pos : 0 < k
  tiny : k ≤ 1/64
  mass : 2 * frame.mass ≤ k/4096
  endA : cap.a = (frame.roof n).a - k
  endB : cap.b = (frame.roof n).b
  ordinary : ∀ i (h : i ≤ n), Graph axes d (atF i h) (frame.roof i)
  last : Graph axes d (gate n).succ cap
  range : ∀ i (h : i ≤ n) x, d.onFace (atF i h) x →
    (788 ≤ (axes.read x).1 ∧ (axes.read x).1 ≤ 832) ∨
      ∀ j, frame.D (axes.read x).1 j < (axes.read x).2.1

namespace Strip
variable (a : Strip d)
abbrev μ := 2 * a.frame.mass

theorem link (i : Fin n) :
    Link a.axes d (hinge i) (a.frame.roof i.val) (a.frame.roof (i.val+1)) := by
  refine ⟨?_,a.ordinary _ i.isLt⟩
  rw [a.tree,hinge,tree_parent]
  exact a.ordinary _ i.isLt.le

theorem endLink : Link a.axes d (gate n) (a.frame.roof n) a.cap := by
  refine ⟨?_,a.last⟩
  rw [a.tree,gate,tree_parent]
  exact a.ordinary _ le_rfl

theorem active {j : Nat} {h : j ≤ n} {x : V} (hx : d.onFace (atF j h) x) :
    (∀ i : Fin n, i.val < j → (a.axes.read x).2.1 ≤ a.frame.D (a.axes.read x).1 i) ∧
    (∀ i : Fin n, j ≤ i.val → a.frame.D (a.axes.read x).1 i ≤ (a.axes.read x).2.1) := by
  let z := a.axes.read x
  have u := (a.ordinary _ h).tight.mp hx.2
  have top (i : Nat) (p : i ≤ n) : (a.frame.roof j).atP z ≤ (a.frame.roof i).atP z := by
    have q := (a.ordinary _ p).below hx.1
    exact (sub_eq_zero.mp u).symm.le.trans (sub_nonpos.mp q)
  rcases a.range _ h _ hx with ⟨low,hi⟩|below
  · have e : (a.frame.slice low hi).Active z.2.1 j := by
      refine ⟨h,fun i p => ?_⟩
      rw [a.frame.level,a.frame.level,← a.frame.roof_at,← a.frame.roof_at]
      exact top i p
    exact (((a.frame.slice low hi).exact_cell _ _).mp e).2
  refine ⟨?_,fun i _ => (below i).le⟩
  intro i ij
  cases j with
  | zero => omega
  | succ j =>
    let t : Fin n := ⟨j,h⟩
    have e := top j (by omega)
    change (a.frame.roof (t.val+1)).atP z ≤ (a.frame.roof t.val).atP z at e
    rw [a.frame.step_gap] at e
    exact False.elim ((lt_add_of_pos_right _ (mul_pos (a.frame.pos t) (sub_pos.mpr (below t)))).not_ge e)

end Strip
end
end Bloom.Spatial.Panel

module
public import Blooming.Frame
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace Bloom.Stop
open Set

theorem penetration {X : Type} [TopologicalSpace X] {s : Set X}
    (conn : IsPreconnected s) {q w : X → ℝ}
    (cq : Continuous q) (cw : Continuous w)
    (zero : ∀ x ∈ s, q x = 0 → 0 < w x)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) (old : q a < 0) (new : 0 ≤ q b) :
    ∃ x ∈ s, q x < 0 ∧ 0 < w x := by
  let u := {x | q x < 0}
  let v := {x | 0 < q x} ∪ {x | 0 < w x}
  have ou : IsOpen u := isOpen_lt cq continuous_const
  have ov : IsOpen v := (isOpen_lt continuous_const cq).union (isOpen_lt continuous_const cw)
  have right (x : X) (h : x ∈ s) (d : 0 ≤ q x) : x ∈ v := by
    rcases d.eq_or_lt with e|e
    · exact Or.inr (zero _ h e.symm)
    exact Or.inl e
  have cov : s ⊆ u ∪ v := by
    intro x h
    exact (lt_or_ge (q x) 0).imp id (right _ h)
  obtain ⟨x,h,l,r⟩ := conn u v ou ov cov ⟨a,ha,old⟩ ⟨b,hb,right _ hb new⟩
  change q x < 0 at l
  change 0 < q x ∨ 0 < w x at r
  exact ⟨x,h,l,Or.resolve_left r (fun e => (lt_asymm l e))⟩

theorem separation {x span ks kd eq eg q g c : ℝ}
    (pos : 0 < kd) (gt : kd < ks)
    (budget : (ks-kd)*eg + kd*eq < kd*(ks*span))
    (side : (ks-kd)*x - ks*span ≥ c*q - eq)
    (tip : kd*x - eg ≤ g) (hit : q = 0) : 0 < g := by
  rw [hit,mul_zero] at side
  have u := mul_le_mul_of_nonneg_left side pos.le
  have v := mul_le_mul_of_nonneg_left tip (sub_nonneg.mpr gt.le)
  exact pos_of_mul_pos_right (show 0 < (ks-kd)*g by linarith) (sub_nonneg.mpr gt.le)

theorem no_bypass {q g C x : ℝ → ℝ} {ks kd span eq eg c : ℝ}
    (cq : Continuous q) (cg : Continuous g) (cc : Continuous C)
    (pos : 0 < kd) (gt : kd < ks)
    (budget : (ks-kd)*eg + kd*eq < kd*(ks*span))
    (side : ∀ t ∈ Icc 0 1, (ks-kd)*x t - ks*span ≥ c*q t - eq)
    (tip : ∀ t ∈ Icc 0 1, kd*x t - eg ≤ g t)
    (safe : ∀ t ∈ Icc 0 1, q t < 0 → g t + C t * q t ≤ 0)
    (old : q 0 < 0) : ∀ b ∈ Icc (0:ℝ) 1, q b < 0 := by
  intro b hb
  by_contra! now
  have zero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hit : q t = 0) : 0 < g t + C t * q t := by
    have h := separation pos gt budget (side _ ht) (tip _ ht) hit
    simpa [hit] using h
  obtain ⟨t,h,a,e⟩ := penetration isPreconnected_Icc cq (cg.add (cc.mul cq)) zero
    (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hb old now
  exact e.not_ge (safe t h a)

theorem edge_section {q e g h c : ℝ} (l : q < 0) (r : 0 < e)
    (gradient : c*(e-q) = g-h) :
    (0 < (e*g-q*h)/(e-q) ↔ 0 < g+c*q) := by
  have d : 0 < e-q := by linarith
  rw [div_pos_iff_of_pos_right d, show e*g-q*h = (g+c*q)*(e-q) by
    linear_combination -q*gradient, mul_pos_iff_of_pos_right d]

end Bloom.Stop
end

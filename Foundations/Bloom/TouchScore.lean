import Bloom.TouchAffine

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Touch
open Sweep V

theorem upper_arc {f : V K → K} (hf : Affine f) {o w p : V K} {s z t : K}
    (hs : 0 ≤ s) (hst : s < t) (lo : s ≤ z) (hi : z ≤ t)
    (u : f (Arc.turn o w p s) ≤ 0) (v : f (Arc.control o w p s t) ≤ 0)
    (r : f (Arc.turn o w p t) ≤ 0) :
    f (Arc.turn o w p z) ≤ 0 ∧
      (f (Arc.turn o w p z) = 0 →
        (z = t ∨ f (Arc.turn o w p s) = 0) ∧
        (z = s ∨ f (Arc.turn o w p t) = 0)) := by
  let D := Arc.total w s z t
  let a := Arc.left w s z t * D⁻¹
  let b := Arc.middle w s z t * D⁻¹
  let c := Arc.right w s z t * D⁻¹
  have ts := OrderedAdd.sub_pos_iff.mpr hst
  have tz := OrderedAdd.sub_nonneg_iff.mpr hi
  have zs := OrderedAdd.sub_nonneg_iff.mpr lo
  have hD : 0 < D := mul_pos (mul_pos ts ts) (Arc.diag w z)
  have ip := inv_pos_iff.mpr hD
  have lt := le_of_lt ip
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg (Arc.sq (t-z)) (le_of_lt (Arc.diag w s))) lt
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (show (0:K) ≤ 2 from by grind) tz) zs)
    (le_of_lt (Arc.den_pos w hs (le_trans hs (le_of_lt hst))))) lt
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (Arc.sq (z-s)) (le_of_lt (Arc.diag w t))) lt
  have inv := Field.mul_inv_cancel (a:=D) (by grind)
  have sum : a+b+c = 1 := by
    unfold a b c
    rw [← Semiring.right_distrib,← Semiring.right_distrib,Arc.add_total]
    exact inv
  have e : Arc.turn o w p z = combine a b c (Arc.turn o w p s)
      (Arc.control o w p s t) (Arc.turn o w p t) := by
    apply Arc.dot_ext
    intro n
    rw [combine,Arc.linear,Arc.linear,Arc.project_scale,Arc.project_scale,Arc.project_scale]
    have eq := Arc.identity n o w p hs (le_trans hs (le_of_lt hst)) z
    unfold D at inv
    unfold a b c D
    grind
  rw [e,hf _ _ _ _ _ _ sum]
  have h := Weight.support ha hb hc sum
    (show 0 ≤ -f (Arc.turn o w p s) from by grind)
    (show 0 ≤ -f (Arc.control o w p s t) from by grind)
    (show 0 ≤ -f (Arc.turn o w p t) from by grind)
  constructor
  · have := h.1
    grind
  · intro e
    obtain ⟨left,_,right⟩ := h.2 (by grind)
    constructor
    · by_cases l : z = t
      · exact .inl l
      · have lz : 0 < t-z := by grind
        have pa : 0 < a := mul_pos (mul_pos (mul_pos lz lz) (Arc.diag w s)) ip
        grind
    · by_cases l : z = s
      · exact .inl l
      · have lz : 0 < z-s := by grind
        have pc : 0 < c := mul_pos (mul_pos (mul_pos lz lz) (Arc.diag w t)) ip
        grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem hull_eq {f : V K → K} (hf : Affine f) {P : V K → Prop} {x : V K}
    (hx : Hull P x) (h : ∀ p, P p → f p = 0) : f x = 0 := by
  induction hx with
  | point h0 => exact h _ h0
  | mix ha hb hc sum _ _ _ e1 e2 e3 =>
    unfold Affine combine at hf
    rw [hf _ _ _ _ _ _ sum,e1,e2,e3]
    grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem repair {P : V K → Prop} {a : K} {x u : V K} (hu : Hull P u)
    (h : a = 0 ∨ Hull P x) : ∃ y, Hull P y ∧ scale a x = scale a y := by
  rcases h with h | h
  · exact ⟨u,hu,by simp only [h,scale,Semiring.zero_mul]⟩
  · exact ⟨x,h,rfl⟩

theorem expose {f : V K → K} (hf : Affine f) {P Q : V K → Prop} {p : V K} (hp : Hull P p)
    (test : ∀ x, P x → f x ≤ 0 ∧ (f x = 0 → Hull Q x)) :
    f p ≤ 0 ∧ (f p = 0 → Hull Q p) := by
  induction hp with
  | point h => exact test _ h
  | @mix a b c x y z ha hb hc ht _ _ _ ix iy iz =>
    unfold Affine combine at hf
    rw [hf _ _ _ _ _ _ ht]
    have h := Weight.support ha hb hc ht
      (show 0 ≤ -f x from by grind)
      (show 0 ≤ -f y from by grind)
      (show 0 ≤ -f z from by grind)
    refine ⟨by have := h.1; grind,?_⟩
    intro e
    obtain ⟨h1,h2,h3⟩ := h.2 (by grind)
    have p1 : a = 0 ∨ Hull Q x := h1.imp_right (fun w => ix.2 (by grind))
    have p2 : b = 0 ∨ Hull Q y := h2.imp_right (fun w => iy.2 (by grind))
    have p3 : c = 0 ∨ Hull Q z := h3.imp_right (fun w => iz.2 (by grind))
    have ex : ∃ u, Hull Q u := by
      rcases p1 with h1|h1
      · rcases p2 with h2|h2
        · exact ⟨z,p3.resolve_left (by grind)⟩
        · exact ⟨y,h2⟩
      · exact ⟨x,h1⟩
    obtain ⟨u,hu⟩ := ex
    obtain ⟨_,px,ex⟩ := repair hu p1
    obtain ⟨_,py,ey⟩ := repair hu p2
    obtain ⟨_,pz,ez⟩ := repair hu p3
    rw [ex,ey,ez]
    exact .mix ha hb hc ht px py pz

end Ref.Touch
end Bloom.Cert

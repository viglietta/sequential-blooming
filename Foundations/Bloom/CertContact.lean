import Bloom.CertApex
import Bloom.CertCommon
import Bloom.CertWeight

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

open V
namespace Hull

theorem ceiling {P : V K → Prop} {n q : V K} {r : K}
    (hq : Hull P q) (le : ∀ p, P p → dot n p ≤ r) : dot n q ≤ r := by
  induction hq with
  | point h => exact le _ h
  | @mix a b c p q t ha hb hc tot _ _ _ ix iy iz =>
    rw [Arc.linear,Arc.linear,Arc.project_scale,Arc.project_scale,Arc.project_scale]
    have h1 := mul_le_mul_of_nonneg_left ix ha
    have h2 := mul_le_mul_of_nonneg_left iy hb
    have h3 := mul_le_mul_of_nonneg_left iz hc
    have e : a*r+b*r+c*r = r := by grind
    grind

theorem extreme {P : V K → Prop} {n u t : V K} {r : K} {A : Prop}
    (h : Hull P u)
    (bound : ∀ p, P p → r ≤ dot n p ∧ (r = dot n p → A ∧ p = t)) :
    r ≤ dot n u ∧ (r = dot n u → A ∧ u = t) := by
  induction h with
  | point h => exact bound _ h
  | @mix a b c p q z ha hb hc tot _ _ _ ix iy iz =>
    rw [Arc.linear,Arc.linear,Arc.project_scale,Arc.project_scale,Arc.project_scale]
    have bnd := Weight.support ha hb hc tot ix.1 iy.1 iz.1
    refine ⟨bnd.1,?_⟩
    intro e
    obtain ⟨h1,h2,h3⟩ := bnd.2 e
    have u1 := h1.imp_right ix.2
    have u2 := h2.imp_right iy.2
    have u3 := h3.imp_right iz.2
    have active : A := by grind
    exact ⟨active,Weight.concentrate tot (u1.imp_right And.right)
      (u2.imp_right And.right) (u3.imp_right And.right)⟩

end Hull
namespace Ref.Sweep.Leaf

variable (sqrt : Root K) {vals : Param → K}

private theorem survivor (params : Brackets bounds vals) {l : Leaf} (mem : l ∈ leaves)
    {p : Corner} (hp : p ∈ l.source) (e : l.exempt (l.high p).tag = true) (z : K) :
    l.apex ≠ [] ∧ position sqrt vals l.key.hinge p z =
      Expr.point sqrt vals (node (l.apex.headD 0)) := by
  obtain ⟨ne,ht⟩ := apex_tag mem hp e
  obtain ⟨tag,fix⟩ := Option.filter_eq_some_iff.mp
    (show retain l.key.hinge p.tag = some (l.apex.headD 0) from ht)
  refine ⟨ne,?_⟩
  unfold position
  rw [frame sqrt params _ _ _ hp _ tag]
  exact stationary _ _ _ (parallel sqrt params fix) z

private theorem one_corner (params : Brackets bounds vals) {l : Leaf} (mem : l ∈ leaves)
    {z : K} (lo : Expr.eval sqrt vals (l.start.getD 0) < z)
    (hi : z ≤ Expr.eval sqrt vals l.finish)
    {p r : Corner} (hp : p ∈ l.source) (hr : r ∈ l.fixed) :
    let x := position sqrt vals l.key.hinge p z
    let y := l.projection sqrt vals r
    let v := dot (l.axis sqrt vals) x
    y ≤ v ∧ (y = v → l.apex ≠ [] ∧ x = Expr.point sqrt vals (node (l.apex.headD 0))) := by
  obtain ⟨a,b,c,ha,hb,hc,pc,tot,eq⟩ := enclose sqrt params mem p (le_of_lt lo) hi
  obtain ⟨hl,hm,hh⟩ := corners hp
  have e := Weight.support ha hb hc tot (comparison sqrt params mem hl hr)
    (comparison sqrt params mem hm hr) (comparison sqrt params mem hh hr)
  have proj : dot (l.axis sqrt vals) (position sqrt vals l.key.hinge p z) =
      a*l.projection sqrt vals (l.low p) + b*l.projection sqrt vals (l.mid p) +
        c*l.projection sqrt vals (l.high p) := by
    rw [eq,Arc.linear,Arc.linear,Arc.project_scale,Arc.project_scale,Arc.project_scale]
    rfl
  dsimp only
  rw [proj]
  refine ⟨e.1,?_⟩
  intro tie
  have pos := pc lo
  have same := (e.2 tie).2.2.resolve_left (by grind)
  by_cases he : l.exempt (l.high p).tag = true
  · exact survivor sqrt params mem hp he z
  · have strict := (signs sqrt params mem).2.2 _ hh _ hr (fun both => he both.1)
    rw [same] at strict
    exact False.elim (lt_irrefl strict)

theorem contact (params : Brackets bounds vals) {l : Leaf} (mem : l ∈ leaves)
    {z : K} (lo : Expr.eval sqrt vals (l.start.getD 0) < z)
    (hi : z ≤ Expr.eval sqrt vals l.finish)
    {q : V K} (hp : l.body sqrt vals z q) (hq : l.obstacle sqrt vals q) :
    l.apex ≠ [] ∧ q = Expr.point sqrt vals (node (l.apex.headD 0)) := by
  let n := l.axis sqrt vals
  suffices ∀ p ∈ l.source,
      let x := position sqrt vals l.key.hinge p z
      dot n q ≤ dot n x ∧ (dot n q = dot n x →
        l.apex ≠ [] ∧ x = Expr.point sqrt vals (node (l.apex.headD 0))) by
    refine (Hull.extreme (n:=n) (r:=dot n q) hp ?_).2 rfl
    rintro _ ⟨p,e,rfl⟩
    exact this p e
  intro p he
  let x := position sqrt vals l.key.hinge p z
  refine ⟨Hull.ceiling hq ?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (one_corner sqrt params mem lo hi he hu).1
  · intro eq
    by_cases h : l.apex ≠ [] ∧ x = Expr.point sqrt vals (node (l.apex.headD 0))
    · exact h
    · have lt : dot n q < dot n x := by
        apply Hull.upper hq
        rintro _ ⟨u,hu,rfl⟩
        have aux := one_corner sqrt params mem lo hi he hu
        apply lt_of_le_of_ne aux.1
        exact fun tie => h (aux.2 tie)
      exact False.elim (lt_irrefl (eq ▸ lt))

end Ref.Sweep.Leaf
end Bloom.Cert

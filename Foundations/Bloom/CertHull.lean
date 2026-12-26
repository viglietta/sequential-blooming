import Bloom.CertArcLink

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

open V

inductive Hull (P : V K → Prop) : V K → Prop where
  | point {p : V K} : P p → Hull P p
  | mix {a b c : K} {p q r : V K} :
      0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c = 1 →
      Hull P p → Hull P q → Hull P r →
      Hull P (scale a p + scale b q + scale c r)

namespace Hull

private theorem strict_mix {a b c x y z r : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (tot : a+b+c = 1)
    (hx : r < x) (hy : r < y) (hz : r < z) :
    r < a*x+b*y+c*z := by
  have x' := OrderedAdd.sub_pos_iff.mpr hx
  have y' := OrderedAdd.sub_pos_iff.mpr hy
  have z' := OrderedAdd.sub_pos_iff.mpr hz
  have ax := mul_nonneg ha (le_of_lt x')
  have by' := mul_nonneg hb (le_of_lt y')
  have cz := mul_nonneg hc (le_of_lt z')
  have sum : 0 < a*(x-r)+b*(y-r)+c*(z-r) := by
    have one : 0 < a ∨ 0 < b ∨ 0 < c := by grind
    rcases one with h | h | h
    · have := mul_pos h x'
      grind
    · have := mul_pos h y'
      grind
    · have := mul_pos h z'
      grind
  have eq : a*(x-r)+b*(y-r)+c*(z-r) = a*x+b*y+c*z-r := by grind
  rw [eq] at sum
  exact OrderedAdd.sub_pos_iff.mp sum

theorem lower {P : V K → Prop} {n p : V K} {r : K}
    (h : Hull P p) (hp : ∀ u, P u → r < dot n u) : r < dot n p := by
  induction h with
  | point h => exact hp _ h
  | mix ha hb hc tot _ _ _ ix iy iz =>
    rw [Arc.linear,Arc.linear,Arc.project_scale,Arc.project_scale,Arc.project_scale]
    exact strict_mix ha hb hc tot ix iy iz

theorem upper {P : V K → Prop} {n p : V K} {r : K}
    (h : Hull P p) (hp : ∀ u, P u → dot n u < r) : dot n p < r := by
  have eq (p : V K) : dot (scale (-1) n) p = - dot n p := by
    simp only [dot,scale]
    grind
  have l : -r < dot (scale (-1) n) p := by
    apply h.lower
    intro q hq
    rw [eq]
    have := hp q hq
    grind
  rw [eq] at l
  grind

theorem separation {P Q : V K → Prop} {n p q : V K}
    (hp : Hull P p) (hq : Hull Q q)
    (h : ∀ u, P u → ∀ v, Q v → dot n u < dot n v) :
    dot n p < dot n q :=
  hp.upper fun u hu => hq.lower (h u hu)

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem nest {P Q : V K → Prop} {p : V K} (h : Hull P p)
    (pq : ∀ u, P u → Hull Q u) : Hull Q p := by
  induction h with
  | point h => exact pq _ h
  | mix ha hb hc tot _ _ _ ix iy iz => exact .mix ha hb hc tot ix iy iz

end Hull
namespace Ref.Sweep.Leaf

variable {vals : Param → K}

def body (sqrt : Root K) (vals : Param → K) (l : Leaf) (z : K) :=
  Hull fun p => ∃ c ∈ l.source, position sqrt vals l.key.hinge c z = p

def obstacle (sqrt : Root K) (vals : Param → K) (l : Leaf) :=
  Hull fun p => ∃ c ∈ l.fixed, Expr.point sqrt vals c.point = p

def envelope (sqrt : Root K) (vals : Param → K) (l : Leaf) :=
  Hull fun p => ∃ c ∈ l.moving, Expr.point sqrt vals c.point = p

theorem swept (sqrt : Root K) (params : Brackets bounds vals) {l : Leaf} (mem : l ∈ leaves)
    {z : K} (lo : Expr.eval sqrt vals (l.start.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals l.finish)
    {p : V K} (hp : l.body sqrt vals z p) : l.envelope sqrt vals p := by
  apply Hull.nest hp
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨a,b,c,ha,hb,hc,_,tot,eq⟩ := enclose sqrt params mem u lo hi
  rw [eq]
  obtain ⟨hl,hm,hr⟩ := corners hu
  exact .mix ha hb hc tot (.point ⟨_,hl,rfl⟩) (.point ⟨_,hm,rfl⟩) (.point ⟨_,hr,rfl⟩)

theorem empty_exempt {l : Leaf} (e : l.common = []) (tag : Tag) : l.exempt tag = false := by
  cases tag <;> simp [exempt,extra,e]

theorem separated (sqrt : Root K) (params : Brackets bounds vals) {l : Leaf} (mem : l ∈ leaves)
    (e : l.common = []) {z : K} (lo : Expr.eval sqrt vals (l.start.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals l.finish)
    {p q : V K} (hp : l.body sqrt vals z p) (hq : l.obstacle sqrt vals q) :
    dot (l.axis sqrt vals) q < dot (l.axis sqrt vals) p := by
  apply Hull.separation hq (swept sqrt params mem lo hi hp)
  rintro _ ⟨r,hr,rfl⟩ _ ⟨u,hu,rfl⟩
  apply (signs sqrt params mem).2.2 u hu r hr
  simp only [empty_exempt e,Bool.false_eq_true,false_and,not_false_eq_true]

theorem disjoint (sqrt : Root K) (params : Brackets bounds vals) {l : Leaf} (mem : l ∈ leaves)
    (e : l.common = []) {z : K} (lo : Expr.eval sqrt vals (l.start.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals l.finish) (p : V K) :
    ¬(l.body sqrt vals z p ∧ l.obstacle sqrt vals p) :=
  fun h => lt_irrefl (separated sqrt params mem e lo hi h.1 h.2)

end Ref.Sweep.Leaf
end Bloom.Cert

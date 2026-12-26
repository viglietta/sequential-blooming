import Bloom.CertArc

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Weight
open V

theorem support {a b c x y z r : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : a+b+c = 1)
    (hx : r ≤ x) (hy : r ≤ y) (hz : r ≤ z) :
    r ≤ a*x+b*y+c*z ∧ (r = a*x+b*y+c*z →
      (a = 0 ∨ r = x) ∧ (b = 0 ∨ r = y) ∧ (c = 0 ∨ r = z)) := by
  have px := mul_nonneg ha (OrderedAdd.sub_nonneg_iff.mpr hx)
  have py := mul_nonneg hb (OrderedAdd.sub_nonneg_iff.mpr hy)
  have pz := mul_nonneg hc (OrderedAdd.sub_nonneg_iff.mpr hz)
  have eq : a*(x-r)+b*(y-r)+c*(z-r) = a*x+b*y+c*z-r := by grind
  have le : 0 ≤ a*x+b*y+c*z-r := by rw [← eq]; grind
  refine ⟨OrderedAdd.sub_nonneg_iff.mp le,?_⟩
  intro e
  rw [← e] at eq
  have helper {s t : K} (hs : 0 ≤ s) (ht : r ≤ t) (h : s*(t-r) ≤ 0) : s = 0 ∨ r = t := by
    by_cases p : 0 < s ∧ r < t
    · have := mul_pos p.1 (OrderedAdd.sub_pos_iff.mpr p.2)
      grind
    grind
  exact ⟨helper ha hx (by grind),helper hb hy (by grind),helper hc hz (by grind)⟩

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [LE K] in
theorem concentrate {a b c : K} {p q r t : V K}
    (ht : a+b+c = 1) (hp : a = 0 ∨ p = t) (hq : b = 0 ∨ q = t) (hr : c = 0 ∨ r = t) :
    scale a p + scale b q + scale c r = t := by
  have eq {w : K} {p : V K} (e : w = 0 ∨ p = t) : scale w p = scale w t := by
    rcases e with e|e <;> rw [e] <;> simp only [scale,Semiring.zero_mul]
  rw [eq hp,eq hq,eq hr]
  cases t
  simp only [scale,add_eq,V.mk.injEq]
  grind

end Weight
end Bloom.Cert

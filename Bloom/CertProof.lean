import Bloom.CertData

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref

variable {vals : Param → K}

theorem order (sqrt : Root K) (params : Brackets bounds vals) (r : Test) (hr : r ∈ tests) :
    r.wellFormed = true ∧ (Expr.row sqrt vals r.pose).Transverse := by
  have ok := List.all_eq_true.mp order_ok.2 r hr
  obtain ⟨hf,hx⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact ⟨hf,Expr.crossing sqrt params hx⟩

theorem barrier (sqrt : Root K) (params : Brackets bounds vals) (r : Barrier) (hr : r ∈ barriers) :
    segment r.src r.i r.j = true ∧
    (Expr.window sqrt vals r.pose).row.Transverse ∧
    (r.lo : K) < (Expr.window sqrt vals r.pose).radial ∧
    (Expr.window sqrt vals r.pose).radial < (r.hi : K) := by
  have ok := List.all_eq_true.mp barriers_ok.2 r hr
  obtain ⟨hf,hx⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact ⟨hf,Expr.piercing sqrt params hx⟩

theorem fractions (sqrt : Root K) (params : Brackets bounds vals) :
    0 < Expr.eval sqrt vals stop ∧ Expr.eval sqrt vals stop < 24/100 ∧
    24/100 < Expr.eval sqrt vals beta ∧ Expr.eval sqrt vals beta < 1 := by
  have ok := stop_ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := ok
  refine ⟨Expr.pos sqrt params h0,?_,?_,?_⟩
  · have hh : 0 < (↑(24:Int) : K) / (↑(100:Int) : K) - Expr.eval sqrt vals stop :=
      Expr.pos sqrt params h1
    rw [Ring.intCast_ofNat 24, Ring.intCast_ofNat 100] at hh
    exact OrderedAdd.sub_pos_iff.mp hh
  · have hh : 0 < Expr.eval sqrt vals beta - (↑(24:Int) : K) / (↑(100:Int) : K) :=
      Expr.pos sqrt params h2
    rw [Ring.intCast_ofNat 24, Ring.intCast_ofNat 100] at hh
    exact OrderedAdd.sub_pos_iff.mp hh
  · have hh : 0 < (↑(1:Int) : K) - Expr.eval sqrt vals beta := Expr.pos sqrt params h3
    simpa only [Ring.intCast_one] using OrderedAdd.sub_pos_iff.mp hh

end Ref
end Bloom.Cert

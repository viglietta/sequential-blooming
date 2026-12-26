import Bloom.CertWitness

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep
open Collapsed V

variable (sqrt : Root K) {vals : Param → K}

theorem realize (params : Brackets bounds vals) {k : Key} (mem : k ∈ proved)
    {z : K} {after : Bool} (initial : after = false → z = Expr.eval sqrt vals (k.lo.getD 0))
    {i : Nat} (hi : i ∈ (if after then k.remaining else k.labels)) :
    k.facePair.body sqrt vals z (Expr.point sqrt vals (node i)) ∧
    k.facePair.obstacle sqrt vals (Expr.point sqrt vals (node i)) := by
  have cert := List.all_eq_true.mp witnesses k mem
  simp only [Key.witnessed,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true] at cert
  have seen : k.seen i = true ∧ (keeps k.hinge i = true ∨ z = 0) := by
    cases e : after with
    | true =>
      rw [e] at hi
      have h := cert.2 i hi
      exact ⟨h.1,.inl h.2⟩
    | false =>
      rw [e] at hi
      obtain ⟨a,h|h⟩ := cert.1 i hi
      · refine ⟨a,.inr ?_⟩
        rw [initial e,Option.isNone_iff_eq_none.mp h]
        exact Ring.intCast_zero
      · exact ⟨a,.inl h⟩
  have h := seen.1
  simp only [Key.seen,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := h
  obtain ⟨x,hx,ex⟩ := recover _ _ _ hp
  obtain ⟨y,hy,ey⟩ := recover _ _ _ hq
  refine ⟨.point ⟨x,hx,?_⟩,.point ⟨y,hy,?_⟩⟩
  · unfold position
    rw [ex,local_tag sqrt params hp i ep]
    rcases seen.2 with h|rfl
    · exact stationary _ _ _ (alias_parallel sqrt params h) _
    · exact zero_turn _ _ _
  · rw [ey]
    exact local_tag sqrt params hq i eq

theorem intersection (params : Brackets bounds vals) {k : Key} (mem : k ∈ proved)
    {z : K} (lo : Expr.eval sqrt vals (k.lo.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals k.hi) (p : V K)
    (after : Bool) (whenAfter : after = true ↔ Expr.eval sqrt vals (k.lo.getD 0) < z) :
    k.facePair.body sqrt vals z p ∧ k.facePair.obstacle sqrt vals p ↔
      k.contactSet sqrt vals after p := by
  constructor
  · exact fun h => all_contacts sqrt params mem lo hi h.1 h.2 whenAfter.mp
  · intro h
    have initial : after = false → z = Expr.eval sqrt vals (k.lo.getD 0) := by grind
    constructor
    · apply Hull.nest h
      rintro _ ⟨i,h,rfl⟩
      exact (realize sqrt params mem initial h).1
    · apply Hull.nest h
      rintro _ ⟨i,h,rfl⟩
      exact (realize sqrt params mem initial h).2

end Ref.Sweep
end Bloom.Cert

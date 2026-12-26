import Bloom.CertContact

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep.Leaf
open V

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem beyond : (side 6 .G .P).all
    (fun p => Expr.positive bounds (p.point.x - (node 17).x)) = true := by decide +kernel

theorem no_extra (sqrt : Root K) {vals : Param → K} (params : Brackets bounds vals)
    {l : Leaf} (key : l.key = ⟨6,.C,.G⟩) :
    ¬ l.obstacle sqrt vals (Expr.point sqrt vals (node 17)) := by
  intro h
  let n : V K := ⟨1,0,0⟩
  have hx (p : V K) : dot n p = p.x := by
    simp only [dot,n]
    grind
  apply lt_irrefl (a:=dot n (Expr.point sqrt vals (node 17)))
  apply Hull.lower h
  rintro _ ⟨p,hp,rfl⟩
  unfold fixed at hp
  rw [key] at hp
  rw [hx,hx]
  apply OrderedAdd.sub_pos_iff.mp
  exact Expr.pos sqrt params (List.all_eq_true.mp beyond p hp)

theorem single (sqrt : Root K) {vals : Param → K} (params : Brackets bounds vals)
    {l : Leaf} (mem : l ∈ leaves) {z : K} (lo : Expr.eval sqrt vals (l.start.getD 0) < z)
    (hi : z ≤ Expr.eval sqrt vals l.finish)
    {q : V K} (hp : l.body sqrt vals z q) (hq : l.obstacle sqrt vals q) :
    ∃ i, l.residual = [i] ∧ q = Expr.point sqrt vals (node i) := by
  have h := contact sqrt params mem lo hi hp hq
  have ok := List.all_eq_true.mp approved l mem
  simp only [checkApex,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have len := ok.1.1
  by_cases e : l.extra = some 17
  · have key := (ok.2.resolve_left (by simp [e])).1
    have eq : q = Expr.point sqrt vals (node 17) := by simpa [apex,e] using h.2
    rw [eq] at hq
    exact False.elim (no_extra sqrt params key hq)
  · simp only [apex,e,ite_false] at len h
    generalize l.residual = cs at len h ⊢
    match cs with
    | [] => exact False.elim (h.1 rfl)
    | [i] => exact ⟨i,rfl,h.2⟩
    | _::_::_ => simp at len

end Ref.Sweep.Leaf
end Bloom.Cert

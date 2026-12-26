import Bloom.CertEquality

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep
open V

def different (i j : Nat) :=
  let d := node i - node j
  decide (i = j) || Expr.positive bounds (dot d d)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem distinct_ok : proved.all (fun k =>
    k.remaining.all fun i => k.remaining.all fun j => different i j) = true := by decide +kernel

theorem distinct (sqrt : Root K) {vals : Param → K} (params : Brackets bounds vals)
    {k : Key} (mem : k ∈ proved) {i j : Nat} (a : i ∈ k.remaining) (b : j ∈ k.remaining)
    (ne : i ≠ j) : Expr.point sqrt vals (node i) ≠ Expr.point sqrt vals (node j) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp distinct_ok k mem) i a) j b
  simp only [different,Bool.or_eq_true,decide_eq_true_eq,ne,false_or] at h
  let d := Expr.point sqrt vals (node i) - Expr.point sqrt vals (node j)
  have hd : 0 < dot d d := Expr.pos sqrt params h
  intro e
  simp only [d,e,dot,sub_eq] at hd
  grind

end Ref.Sweep
end Bloom.Cert

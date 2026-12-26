import Bloom.CertSweep

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep
open V

def actual (q : V Int) : V K := ⟨(q.x:K),(q.y:K),(q.z:K)⟩

namespace Leaf

def axis (sqrt : Root K) (vals : Param → K) (l : Leaf) : V K :=
  let q := actual l.q
  match l.common with
  | [i,j] => cross q (Expr.point sqrt vals (node i) - Expr.point sqrt vals (node j))
  | _ => q

def projection (sqrt : Root K) (vals : Param → K) (l : Leaf) (p : Corner) :=
  dot (l.axis sqrt vals) (Expr.point sqrt vals p.point)

def Separated (sqrt : Root K) (vals : Param → K) (l : Leaf) : Prop :=
  l.metadata = true ∧
  Expr.eval sqrt vals (l.start.getD 0) < Expr.eval sqrt vals l.finish ∧
  ∀ p ∈ l.moving, ∀ r ∈ l.fixed,
    ¬(l.exempt p.tag = true ∧ l.exempt r.tag = true) →
    l.projection sqrt vals r < l.projection sqrt vals p

omit [LE K] [LT K] [LawfulOrderLT K] [OrderedRing K] [IsLinearOrder K] in
theorem scalar_triple (q e p r : V K) :
    dot q (cross e (p-r)) = dot (cross q e) p - dot (cross q e) r := by
  simp only [dot,cross,sub_eq]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [OrderedRing K] [IsLinearOrder K] in
theorem linear (q p r : V K) : dot q (p-r) = dot q p - dot q r := by
  simp only [dot,sub_eq]
  grind

omit [LT K] [LawfulOrderLT K] [OrderedRing K] [IsLinearOrder K] in
theorem kernel_value (sqrt : Root K) (vals : Param → K) (l : Leaf) (p r : Corner) :
    Expr.eval sqrt vals (dot (direction l.q) (l.difference p r)) =
      l.projection sqrt vals p - l.projection sqrt vals r := by
  unfold projection axis difference
  generalize l.common = a
  match a with
  | [] | [_] | _::_::_::_ =>
    exact linear (actual l.q) (Expr.point sqrt vals p.point) (Expr.point sqrt vals r.point)
  | [i,j] =>
    exact scalar_triple (actual l.q)
      (Expr.point sqrt vals (node i) - Expr.point sqrt vals (node j))
      (Expr.point sqrt vals p.point) (Expr.point sqrt vals r.point)

theorem sound (sqrt : Root K) {vals : Param → K} (params : Brackets bounds vals)
    {l : Leaf} (ok : l.check = true) : l.Separated sqrt vals := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  refine ⟨ok.1.1,OrderedAdd.sub_pos_iff.mp (Expr.pos sqrt params ok.1.2),?_⟩
  intro p hp r hr ne
  have h := ok.2 p hp r hr
  simp only [strict,Bool.or_eq_true,Bool.and_eq_true,ne,false_or] at h
  have pos := Expr.pos sqrt params h
  rw [kernel_value] at pos
  exact OrderedAdd.sub_pos_iff.mp pos

end Leaf
end Ref.Sweep
end Bloom.Cert

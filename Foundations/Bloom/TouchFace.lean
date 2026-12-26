import Bloom.TouchContact

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Touch
open Sweep V

variable (sqrt : Root K) {vals : Param → K}

def value (vals : Param → K) (b : Plane) (x : V K) :=
  dot (Expr.point sqrt vals b.N) x - Expr.eval sqrt vals b.B

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem affine_value (vals : Param → K) (b : Plane) : Affine (value sqrt vals b) :=
  affine_dot _ _

theorem zero_value (params : Brackets bounds vals) {f : Face} {i : Nat} (hi : i ∈ cycle f) :
    value sqrt vals (plane f) (Expr.point sqrt vals (node i)) = 0 := by
  unfold value
  rw [show dot _ _ = _ from planar sqrt params hi]
  grind

structure RootA (vals : Param → K) : Prop where
  near : Expr.eval sqrt vals (arriveA.right 22) = 0
  far : Expr.eval sqrt vals (arriveA.right 23) = 0
  tangent : Expr.eval sqrt vals (arriveA.middle 22) = 0

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem RootA.flat (e : RootA sqrt vals) : arriveA.Flat sqrt vals ∧ departA.Flat sqrt vals := by
  have ends : ∀ i ∈ [22,23], Expr.eval sqrt vals (arriveA.right i) = 0 := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact e.near
    · exact e.far
  constructor
  · refine ⟨(by intro i hi; cases hi),?_,ends⟩
    intro i hi
    have h : i = 22 := List.mem_singleton.mp hi
    exact h.symm ▸ e.tangent
  · refine ⟨?_,(by intro i hi; cases hi),(by intro i hi; cases hi)⟩
    intro i hi
    exact ends i hi

def At (vals : Param → K) (k : Key) (z : K) (p : V K) :=
  k.facePair.body sqrt vals z p ∧ k.facePair.obstacle sqrt vals p

theorem approach_a (params : Brackets bounds vals) (e : RootA sqrt vals)
    {z : K} (hz : arriveA.Range sqrt vals z) {p : V K} (hit : At sqrt vals ca z p) :
    z = Expr.eval sqrt vals 1 ∧ arriveA.ridge sqrt vals z [22,23] p := by
  let t := Expr.eval sqrt vals stop
  let f := fun x => value sqrt vals c (motion sqrt vals .c true t x)
  have affine : Affine f := affine_turn (affine_value sqrt vals c) _ _ _
  apply Chart.end_time sqrt params arriveA_ok rfl
  refine Chart.backward sqrt params rfl affine ?_ arriveA_ok (RootA.flat sqrt e).1 ?_ hz hit.1 hit.2
  · intro x
    change value sqrt vals c (Expr.point sqrt vals (spinPt .c true stop x)) = _
    rw [spin_eq]
  · intro i hi
    change value sqrt vals c (motion sqrt vals .c true t
      (Expr.point sqrt vals (spinPt .c false stop (node i)))) = 0
    rw [spin_eq]
    unfold t
    rw [undo]
    exact zero_value sqrt params (f:=.c) hi

theorem release_a (params : Brackets bounds vals) (e : RootA sqrt vals)
    {z : K} (hz : departA.Range sqrt vals z) {p : V K} (hit : At sqrt vals ra z p) :
    z = Expr.eval sqrt vals stop ∧ departA.ridge sqrt vals z [22,23] p := by
  apply Chart.start_time sqrt params departA_ok rfl
  refine Chart.backward sqrt params rfl (affine_value sqrt vals c) (fun _ => rfl)
    departA_ok (RootA.flat sqrt e).2 ?_ hz hit.1 hit.2
  exact fun _ hi => zero_value sqrt params (f:=.c) hi

end Ref.Touch
end Bloom.Cert

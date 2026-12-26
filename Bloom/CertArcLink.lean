import Bloom.CertArc
import Bloom.CertArcs

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep

open V

def origin (sqrt : Root K) (vals : Param → K) (f : Face) :=
  Expr.point sqrt vals (node (anchor f))

def vector (sqrt : Root K) (vals : Param → K) (f : Face) :=
  Expr.point sqrt vals (w f)

def position (sqrt : Root K) (vals : Param → K) (f : Face) (p : Corner) (z : K) :=
  Arc.turn (origin sqrt vals f) (vector sqrt vals f) (Expr.point sqrt vals p.point) z

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem zero_turn (o w p : V K) : Arc.turn o w p 0 = p := by
  unfold Arc.turn
  cases p
  simp only [add_eq,scale,dot,cross,V.mk.injEq]
  grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem turn_eq (sqrt : Root K) (vals : Param → K) (f : Face) (p : Corner) (z : Option X) :
    Expr.point sqrt vals (turn f z p).point =
      position sqrt vals f p (Expr.eval sqrt vals (z.getD 0)) := by
  cases z with
  | none =>
    change Expr.point sqrt vals p.point = Arc.turn _ _ _ (↑(0:Int) : K)
    rw [Ring.intCast_zero, zero_turn]
  | some a =>
    let w := scale (Expr.eval sqrt vals a) (vector sqrt vals f)
    let d := Expr.point sqrt vals p.point - origin sqrt vals f
    change Expr.point sqrt vals p.point +
        scale ((↑(2:Int) : K)/((↑(1:Int) : K) + dot w w)) (cross w (d + cross w d)) = _
    rw [Ring.intCast_ofNat 2,Ring.intCast_one]
    rfl

namespace Leaf

def low (l : Leaf) (p : Corner) := turn l.key.hinge l.start p
def high (l : Leaf) (p : Corner) := turn l.key.hinge (some l.finish) p

def mid (l : Leaf) (p : Corner) : Corner :=
  let f := l.key.hinge
  let s := l.start.getD 0
  let t := l.finish
  let o := node (anchor f)
  let a := w f
  let d := (t-s)/(1+s*t*dot a a)
  let x := l.low p
  ⟨x.point + scale d (cross a (x.point-o)),retain f x.tag⟩

theorem corners {l : Leaf} {p : Corner} (hp : p ∈ l.source) :
    l.low p ∈ l.moving ∧ l.mid p ∈ l.moving ∧ l.high p ∈ l.moving := by
  have h1 : l.low p ∈ l.left := List.mem_map.mpr ⟨p,hp,rfl⟩
  have h2 : l.mid p ∈ l.tangent := List.mem_map.mpr ⟨l.low p,h1,rfl⟩
  have h3 : l.high p ∈ l.right := List.mem_map.mpr ⟨p,hp,rfl⟩
  simp only [moving,List.mem_append]
  exact ⟨.inl (.inl h1),.inl (.inr h2),.inr h3⟩

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem mid_eq (sqrt : Root K) (vals : Param → K) (l : Leaf) (p : Corner) :
    Expr.point sqrt vals (l.mid p).point =
      Arc.control (origin sqrt vals l.key.hinge) (vector sqrt vals l.key.hinge)
        (Expr.point sqrt vals p.point) (Expr.eval sqrt vals (l.start.getD 0))
        (Expr.eval sqrt vals l.finish) := by
  let a := Expr.point sqrt vals (turn l.key.hinge l.start p).point
  let o := origin sqrt vals l.key.hinge
  let w := vector sqrt vals l.key.hinge
  let s := Expr.eval sqrt vals (l.start.getD 0)
  let t := Expr.eval sqrt vals l.finish
  change a + scale ((t-s)/((↑(1:Int) : K)+s*t*dot w w)) (cross w (a-o)) = _
  dsimp only [a]
  rw [Ring.intCast_one,turn_eq]
  rfl

theorem start_nonnegative (sqrt : Root K) {vals : Param → K}
    (params : Brackets bounds vals) (l : Leaf) :
    0 ≤ Expr.eval sqrt vals (l.start.getD 0) := by
  have ok := stop_ok
  simp only [Bool.and_eq_true] at ok
  have h0 := le_of_lt (Expr.pos sqrt params ok.1.1.1)
  have z0 : 0 ≤ Expr.eval sqrt vals 0 := by
    change (0:K) ≤ (↑(0:Int) : K)
    rw [Ring.intCast_zero]
    exact le_refl _
  have o1 : 0 ≤ Expr.eval sqrt vals 1 := by
    change (0:K) ≤ (↑(1:Int) : K)
    rw [Ring.intCast_one]
    grind
  have hs : 0 ≤ Expr.eval sqrt vals (l.key.lo.getD 0) := by
    unfold Key.lo before
    split
    · split
      · exact h0
      · exact o1
    · exact z0
  have ht : 0 ≤ Expr.eval sqrt vals l.key.hi := by
    unfold Key.hi
    split
    · exact h0
    · exact o1
  unfold start
  split
  · change 0 ≤ (Expr.eval sqrt vals (l.key.lo.getD 0) + Expr.eval sqrt vals l.key.hi)
      / (↑(2:Int) : K)
    rw [Ring.intCast_ofNat 2,Field.div_eq_mul_inv]
    exact mul_nonneg (by grind) (inv_nonneg_iff.mpr (by grind))
  · exact hs

theorem enclose (sqrt : Root K) {vals : Param → K} (params : Brackets bounds vals)
    {l : Leaf} (mem : l ∈ leaves) (p : Corner)
    {z : K} (lo : Expr.eval sqrt vals (l.start.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals l.finish) :
    ∃ a b c : K, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      (Expr.eval sqrt vals (l.start.getD 0) < z → 0 < c) ∧ a+b+c = 1 ∧
      position sqrt vals l.key.hinge p z =
        scale a (Expr.point sqrt vals (l.low p).point) +
        scale b (Expr.point sqrt vals (l.mid p).point) +
        scale c (Expr.point sqrt vals (l.high p).point) := by
  unfold low high
  rw [turn_eq,turn_eq,mid_eq]
  exact Arc.triangle _ _ _ (start_nonnegative sqrt params l) (signs sqrt params mem).2.1 lo hi

end Leaf
end Ref.Sweep
end Bloom.Cert

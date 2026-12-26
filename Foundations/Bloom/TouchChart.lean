import Bloom.TouchScore

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Touch
open Sweep V

def corner (n : Nat) (f frame : Face) (i : Nat) : Corner :=
  (between f frame).foldl (fun v z =>
    let t := before n z
    turn z (if z ∈ path f then t else t.map Neg.neg) v) ⟨node i,some i⟩

def bodyPt (k : Key) (i : Nat) := corner k.stage k.moving k.hinge i
def fixedPt (k : Key) (i : Nat) := corner k.stage k.fixed (parent k.hinge) i

def spinPt (f : Face) (back : Bool) (s : X) (p : Pt) :=
  (turn f (some (if back then -s else s)) ⟨p,none⟩).point

def direction (back : Bool) (f : Face) := if back then scale (-1) (w f) else w f

def controlPt (f : Face) (back : Bool) (s t : X) (p : Pt) :=
  let a := spinPt f back s p
  let d := direction back f
  a + scale ((t-s)/(1+s*t*dot d d)) (cross d (a-node (anchor f)))

def vectorAt (sqrt : Root K) (vals : Param → K) (back : Bool) (f : Face) :=
  if back then scale (-1) (vector sqrt vals f) else vector sqrt vals f

def motion (sqrt : Root K) (vals : Param → K) (f : Face) (back : Bool) (z : K) (p : V K) :=
  Arc.turn (origin sqrt vals f) (vectorAt sqrt vals back f) p z

section
variable (sqrt : Root K) (vals : Param → K)
omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem direction_eq (back : Bool) (f : Face) :
    Expr.point sqrt vals (direction back f) = vectorAt sqrt vals back f := by
  cases back
  · rfl
  · change scale (-(↑(1:Int):K)) (vector sqrt vals f) = _
    rw [Ring.intCast_one]
    rfl

theorem spin_eq (f : Face) (back : Bool) (s : X) (p : Pt) :
    Expr.point sqrt vals (spinPt f back s p) =
    motion sqrt vals f back (Expr.eval sqrt vals s) (Expr.point sqrt vals p) := by
  unfold spinPt
  rw [turn_eq]
  cases back
  · rfl
  · let d := vector sqrt vals f
    let z := Expr.eval sqrt vals s
    have neg : scale (-z) d = scale z (scale (-1) d) := by
      simp only [scale,V.mk.injEq]
      grind
    change Arc.turn _ d _ (-z) = Arc.turn _ (scale (-1) d) _ z
    unfold Arc.turn
    rw [neg]

theorem control_eq (f : Face) (back : Bool) (s t : X) (p : Pt) :
    Expr.point sqrt vals (controlPt f back s t p) =
    Arc.control (origin sqrt vals f) (vectorAt sqrt vals back f)
      (Expr.point sqrt vals p) (Expr.eval sqrt vals s) (Expr.eval sqrt vals t) := by
  let a := Expr.point sqrt vals (spinPt f back s p)
  let d := Expr.point sqrt vals (direction back f)
  let o := origin sqrt vals f
  let u := Expr.eval sqrt vals s
  let v := Expr.eval sqrt vals t
  change a + scale ((v-u)/((↑(1:Int) : K)+u*v*dot d d)) (cross d (a-o)) = _
  dsimp only [a,d]
  rw [Ring.intCast_one,spin_eq,direction_eq]
  rfl
end

theorem undo (sqrt : Root K) (vals : Param → K) (f : Face) (z : K) (p : V K) :
    motion sqrt vals f true z (motion sqrt vals f false z p) = p :=
  inverse _ _ _ _

theorem redo (sqrt : Root K) (vals : Param → K) (f : Face) (z : K) (p : V K) :
    motion sqrt vals f false z (motion sqrt vals f true z p) = p := by
  let d := vector sqrt vals f
  have neg : scale (-1) (scale (-1) d) = d := by
    unfold d vector
    simp only [Expr.point,scale,V.mk.injEq]
    grind
  have h := inverse (origin sqrt vals f) (scale (-1) d) p z
  rw [neg] at h
  exact h

structure Chart where
  k : Key
  back : Bool
  score : Pt → X
  early : List Nat
  tangent : List Nat
  late : List Nat

namespace Chart

def labels (a : Chart) := cycle (if a.back then a.k.fixed else a.k.moving)
def sample (a : Chart) (i : Nat) := (if a.back then fixedPt a.k i else bodyPt a.k i).point
def s (a : Chart) := a.k.lo.getD 0
def t (a : Chart) := a.k.hi
def left (a : Chart) (i : Nat) := a.score (spinPt a.k.hinge a.back a.s (a.sample i))
def middle (a : Chart) (i : Nat) := a.score (controlPt a.k.hinge a.back a.s a.t (a.sample i))
def right (a : Chart) (i : Nat) := a.score (spinPt a.k.hinge a.back a.t (a.sample i))

def test (xs : List Nat) (i : Nat) (e : X) := decide (i ∈ xs) || Expr.positive bounds (-e)
def check (a : Chart) :=
  Expr.positive bounds (a.t-a.s) &&
  a.labels.all fun i =>
    test a.early i (a.left i) && test a.tangent i (a.middle i) && test a.late i (a.right i)

def Flat (sqrt : Root K) (vals : Param → K) (a : Chart) :=
  (∀ i ∈ a.early, Expr.eval sqrt vals (a.left i) = 0) ∧
  (∀ i ∈ a.tangent, Expr.eval sqrt vals (a.middle i) = 0) ∧
  (∀ i ∈ a.late, Expr.eval sqrt vals (a.right i) = 0)

def Pattern (sqrt : Root K) (vals : Param → K) (a : Chart) (z : K) (i : Nat) :=
  (z = Expr.eval sqrt vals a.t ∨ i ∈ a.early) ∧
  (z = Expr.eval sqrt vals a.s ∨ i ∈ a.late)

theorem bound (sqrt : Root K) {vals : Param → K} (params : Brackets bounds vals)
    {xs : List Nat} {i : Nat} {e : X} (h : test xs i e = true)
    (flat : i ∈ xs → Expr.eval sqrt vals e = 0) :
    Expr.eval sqrt vals e ≤ 0 ∧ (Expr.eval sqrt vals e = 0 → i ∈ xs) := by
  by_cases mem : i ∈ xs
  · rw [flat mem]
    exact ⟨le_refl _,fun _ => mem⟩
  · simp only [test,mem,decide_false,Bool.false_or] at h
    have hn : 0 < -Expr.eval sqrt vals e := Expr.pos sqrt params h
    grind

def Range (sqrt : Root K) (vals : Param → K) (a : Chart) (z : K) :=
  Expr.eval sqrt vals a.s ≤ z ∧ z ≤ Expr.eval sqrt vals a.t

theorem upper (sqrt : Root K) {vals : Param → K} (params : Brackets bounds vals)
    {a : Chart} {f : V K → K} (hf : Affine f)
    (hs : ∀ x, Expr.eval sqrt vals (a.score x) = f (Expr.point sqrt vals x))
    (ok : a.check = true) (flat : a.Flat sqrt vals)
    {z : K} (hz : a.Range sqrt vals z) {i : Nat} (hi : i ∈ a.labels) :
    let x := motion sqrt vals a.k.hinge a.back z (Expr.point sqrt vals (a.sample i))
    f x ≤ 0 ∧ (f x = 0 → a.Pattern sqrt vals z i) := by
  obtain ⟨step,all⟩ := Bool.and_eq_true _ _ |>.mp ok
  have strict : 0 < Expr.eval sqrt vals a.t - Expr.eval sqrt vals a.s :=
    Expr.pos sqrt params step
  have pos : 0 ≤ Expr.eval sqrt vals a.s := Leaf.start_nonnegative sqrt params a.k.facePair
  have tests := List.all_eq_true.mp all i hi
  simp only [Bool.and_eq_true] at tests
  have l := bound sqrt params tests.1.1 (flat.1 i)
  have m := bound sqrt params tests.1.2 (flat.2.1 i)
  have r := bound sqrt params tests.2 (flat.2.2 i)
  rw [left,hs,spin_eq] at l
  rw [middle,hs,control_eq] at m
  rw [right,hs,spin_eq] at r
  have h := upper_arc hf pos (OrderedAdd.sub_pos_iff.mp strict) hz.1 hz.2 l.1 m.1 r.1
  refine ⟨h.1,fun e => ?_⟩
  obtain ⟨hl,hr⟩ := h.2 e
  exact ⟨hl.imp_right l.2,hr.imp_right r.2⟩

end Chart

end Ref.Touch
end Bloom.Cert

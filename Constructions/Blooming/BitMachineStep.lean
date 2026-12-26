import Blooming.BitMachineTypes

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

variable {i j k t w : Word → Nat}

theorem bump (a : Num i) (b : Num j) (c : Num k) (d : Num t) (v : Bool) :
    R (fun z => advance (i z) (j z) (k z) (t z) v) :=
  R.scan a b c.increment (d.plus (Num.fixed _))

theorem scanOp (p : Num w) (a : Num i) (b : Num j) (c : Num k) (d : Num t) (m : Bool) :
    A (fun z => act (w z) (.scan (i z) (j z) (k z) (t z)) (.op m)) := by
  have tail := A.ifP (b.less a) (A.go (R.scan a b.increment (Num.fixed 0) d.half))
    (A.stopFlag d.odd)
  cases m
  · have row := A.ifP (c.eq (Num.fixed 0))
      (A.ask .a (q:=fun z => advance (i z) (j z) (k z) (t z)) b (bump a b c d))
      (A.ask .b (q:=fun z => advance (i z) (j z) (k z) (t z)) b (bump a b c d))
    refine (A.ifP (c.less (Num.fixed 2)) row tail).eq (fun z => ?_)
    simp only [act,step,Columns.rows,Bool.false_eq_true,ite_false]
    split_ifs <;> rfl
  · have col := A.ask .a (q:=fun z v =>
      if v then .extra (i z) (j z) (k z) (t z) else advance (i z) (j z) (k z) (t z) false)
      c (fun v => by
        cases v
        · exact bump a b c d false
        · exact R.extra a b c d)
    simp only [act,step,Columns.rows,ite_true]
    exact A.ifP (c.less p) (A.ifP (c.lessEq b) col (A.go (bump a b c d false))) tail

theorem cmpOp (w : Word → Nat) (a : Num i) (b : Num j) :
    A (fun z => act (w z) (.cmp (i z) (j z)) .cond) := by
  refine (A.ifP (b.eq (Num.fixed 0)) (A.go (R.emit a true))
    (A.ask .a (q:=fun z => .second (i z) (j z - 1)) b.pred (R.second a b.pred))).eq ?_
  intro z
  cases j z <;> rfl

theorem caseOp {h : Word → Action → Word} (p : Num w) (f : ReadAction h) (l : Label) :
    ReadReg (fun z r => h z (act (w z) r l)) := by
  constructor
  · intro i a
    cases l with
    | lit v => exact f.stop v
    | op => exact f.go (R.scan a (Num.fixed 0) (Num.fixed 0) (Num.fixed 0))
    | cond => exact f.go (R.cmp a p)
  · intro i j k t a b c d
    cases l with
    | op m => exact scanOp p a b c d m h f
    | _ => exact f.stop false
  · intro i j k t a b c d
    cases l with
    | op =>
      exact f.ask .b (q:=fun z => advance (i z) (j z) (k z) (t z))
        (b.minus c) (bump a b c d)
    | _ => exact f.stop false
  · intro i j a b
    cases l with
    | cond => exact cmpOp w a b h f
    | op m =>
      refine polyTime_congr (fun z => ?_) (f.stop false)
      cases j z <;> rfl
    | lit => exact f.stop false
  · intro i j a b v
    cases l with
    | cond =>
      exact f.ask .b (q:=fun z u => if v = u then .cmp (i z) (j z) else .emit (i z) u)
        b (fun u => by
          by_cases e : v = u
          · simp only [e,ite_true];exact R.cmp a b
          · simp only [e,ite_false];exact R.emit a u)
    | _ => exact f.stop false
  · intro i a v
    cases l with
    | cond => exact f.ask (if v then .yes else .no) (q:=fun _ => .answer) a R.answer
    | _ => exact f.stop false
  · intro v
    cases l <;> exact f.stop v

end Bloom.Search.RealSpace.Radical.Bits.Machine

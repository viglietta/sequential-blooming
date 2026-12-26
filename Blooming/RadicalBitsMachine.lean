import Blooming.RadicalBitsNat
import Blooming.RadicalBitsColumns

namespace Bloom.Search.RealSpace.Radical.Bits

inductive Port | a | b | yes | no

def child : Expr → Port → Expr
  | .op _ x _, .a | .cond x _ _ _, .a => x
  | .op _ _ y, .b | .cond _ y _ _, .b => y
  | .cond _ _ t _, .yes => t
  | .cond _ _ _ f, .no => f
  | _,_ => .lit 0

inductive Reg
  | boot (i : Nat)
  | scan (i j k t : Nat)
  | extra (i j k t : Nat)
  | cmp (i j : Nat)
  | second (i j : Nat) (left : Bool)
  | emit (i : Nat) (yes : Bool)
  | answer (out : Bool)

def Reg.fits (w : Nat) : Reg → Prop
  | boot i => i ≤ 2*w
  | scan i j k t | extra i j k t => i ≤ 2*w ∧ j ≤ 2*w ∧ k ≤ 2*w ∧ t ≤ 2*w
  | cmp i j | second i j _ => i ≤ 2*w ∧ j ≤ 2*w
  | emit i _ => i ≤ 2*w
  | answer _ => True

inductive Action
  | stop (b : Bool)
  | go (r : Reg)
  | ask (p : Port) (i : Nat) (reply : Bool → Reg)

def advance (i j k t : Nat) (b : Bool) := Reg.scan i j (k+1) (t + if b then 1 else 0)

def step (w : Nat) : Expr → Reg → Action
  | _,.answer b => .stop b
  | .lit n,.boot i => .stop (n.testBit i)
  | .op ..,.boot i => .go (.scan i 0 0 0)
  | .op m _ _,.scan i j k t =>
    if k < Columns.rows m w then
      if m then
        if k ≤ j then
          .ask .a k (fun b => if b then .extra i j k t else advance i j k t false)
        else .go (advance i j k t false)
      else .ask (if k = 0 then .a else .b) j (advance i j k t)
    else if j < i then .go (.scan i (j+1) 0 (t / 2))
    else .stop (decide (t % 2 = 1))
  | .op ..,.extra i j k t => .ask .b (j-k) (advance i j k t)
  | .cond ..,.boot i => .go (.cmp i w)
  | .cond ..,.cmp i 0 => .go (.emit i true)
  | .cond ..,.cmp i (j+1) => .ask .a j (.second i j)
  | .cond ..,.second i j left =>
      .ask .b j (fun b => if left = b then .cmp i j else .emit i b)
  | .cond ..,.emit i t => .ask (if t then .yes else .no) i .answer
  | _,_ => .stop false

inductive Run (w : Nat) : Nat → Expr → Reg → Bool → Prop
  | stop {d e r b} : Reg.fits w r → step w e r = .stop b → Run w d e r b
  | go {d e r q b} : Reg.fits w r → step w e r = .go q → Run w d e q b → Run w d e r b
  | ask {d e r p i k v b} : Reg.fits w r → step w e r = .ask p i k →
      Run w d (child e p) (.boot i) v → Run w (d+1) e (k v) b → Run w (d+1) e r b

variable {w d : Nat} {x : Expr}
def Ready (w d : Nat) (x : Expr) :=
  ∀ i, i < w → Run w d x (.boot i) (x.val.testBit i)

theorem answer (w d : Nat) (e : Expr) (b : Bool) : Run w d e (.answer b) b :=
  .stop trivial (by cases e <;> rfl)

end Bloom.Search.RealSpace.Radical.Bits

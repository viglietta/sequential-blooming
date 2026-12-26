import Blooming.RadicalBitsCompare

namespace Bloom.Search.RealSpace.Radical.Bits
open Columns

variable {a b : Expr} {m out : Bool} {w d i j k t : Nat}

private theorem process (ha : Ready w d a) (hb : Ready w d b)
    (fits : Reg.fits w (.scan i j k t)) (hj : j < w) (hk : k < rows m w)
    (next : Run w (d+1) (.op m a b)
      (advance i j k t ((row m a.val b.val k).testBit j)) out) :
    Run w (d+1) (.op m a b) (.scan i j k t) out := by
  cases m with
  | false =>
    by_cases h : k = 0
    · simp only [row,Bool.false_eq_true,ite_false,h,ite_true] at next
      exact .ask fits (p:=.a) (i:=j) (k:=advance i j k t) (by rw [step,ite_eq_left hk];simp [h]) (ha j hj) (by simpa [h] using next)
    · simp only [row,Bool.false_eq_true,ite_false,h] at next
      exact .ask fits (p:=.b) (i:=j) (k:=advance i j k t) (by rw [step,ite_eq_left hk];simp [h]) (hb j hj) next
  | true =>
    simp only [row,ite_true] at next
    by_cases kj : k ≤ j
    · refine .ask fits (p:=.a) (i:=k)
        (k:=fun v => if v then .extra i j k t else advance i j k t false)
        (by simp only [step,hk,kj,ite_true]) (ha k (by omega)) ?_
      cases u : a.val.testBit k
      · simp [u] at next
        exact next
      · simp [u,Nat.testBit_mul_two_pow,kj] at next
        exact .ask fits rfl (hb (j-k) (by omega)) next
    · have q : (row true a.val b.val k).testBit j = false := by
        simp only [row,ite_true]
        split <;> simp [Nat.testBit_mul_two_pow,kj]
      simp only [row,ite_true] at q
      rw [q] at next
      exact .go fits (by simp only [step,hk,kj,ite_true,ite_false]) next

private theorem complete (ha : Ready w d a) (hb : Ready w d b) (hw : 2 ≤ w)
    (hi : i < w) (hj : j < w)
    (next : Run w (d+1) (.op m a b) (.scan i j (rows m w)
      (acc (row m a.val b.val) (rows m w) j (rows m w))) out) :
    Run w (d+1) (.op m a b) (.scan i j 0
      (carry (row m a.val b.val) (rows m w) j)) out := by
  let x := row m a.val b.val
  let r := rows m w
  have hr : r ≤ w := by simp [r,rows];split <;> omega
  have scan (k : Nat) (hk : k ≤ r) :
      Run w (d+1) (.op m a b) (.scan i j k (acc x r j k)) out := by
    induction hk using Nat.decreasingInduction with
    | self => exact next
    | of_succ k h ih =>
      have s := bound x r j k
      refine process ha hb (by simp only [Reg.fits];omega) hj h ?_
      rw [acc_next] at ih
      exact ih
  simpa only [acc_start] using scan 0 (Nat.zero_le _)

theorem Ready.op (ha : Ready w d a) (hb : Ready w d b) (hw : 2 ≤ w) (sa : a.val < 2^w) :
    Ready w (d+1) (.op m a b) := by
  intro i hi
  let x := row m a.val b.val
  let r := rows m w
  have hr : r ≤ w := by simp [r,rows];split <;> omega
  have scan (j : Nat) (hj : j ≤ i) :
      Run w (d+1) (.op m a b) (.scan i j 0 (carry x r j))
        ((Expr.op m a b).val.testBit i) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have t := bound x r i r
      apply complete ha hb hw hi hi
      change Run _ _ _ (.scan i i r (acc x r i r)) _
      rw [Expr.val,← sum_rows m w a.val b.val sa,bit]
      exact .stop (by simp only [Reg.fits];omega) (by simp [step,r,x])
    | of_succ j hj ih =>
      have t := bound x r j r
      apply complete ha hb hw hi (by omega)
      change Run _ _ _ (.scan i j r (acc x r j r)) _
      rw [carry_next] at ih
      exact .go (by simp only [Reg.fits];omega) (by simp [step,r,show j < i from hj]) ih
  have start := scan 0 (Nat.zero_le _)
  rw [carry_zero] at start
  exact .go (by simp only [Reg.fits];omega) rfl start

theorem ready {e : Expr} (h : e.Within w) (hw : 2 ≤ w) (k : e.depth ≤ d) :
    Ready w d e := by
  induction e generalizing d with
  | lit v =>
    intro i hi
    exact .stop (by simp only [Reg.fits];omega) rfl
  | op m a b x y =>
    simp only [Expr.depth] at k
    cases d with
    | zero => omega
    | succ d =>
      exact (x h.2.1 (d:=d) (by omega)).op (y h.2.2 (d:=d) (by omega)) hw h.2.1.lt
  | cond a b y n l r u v =>
    simp only [Expr.depth] at k
    cases d with
    | zero => omega
    | succ d =>
      exact (l h.2.1 (d:=d) (by omega)).cond (r h.2.2.1 (d:=d) (by omega))
        (u h.2.2.2.1 (d:=d) (by omega)) (v h.2.2.2.2 (d:=d) (by omega))
        h.2.1.lt h.2.2.1.lt

end Bloom.Search.RealSpace.Radical.Bits

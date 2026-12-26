import Blooming.RadicalBitsMachine

namespace Bloom.Search.RealSpace.Radical.Bits

private theorem digits_eq {x y j : Nat} (p : x / 2^(j+1) = y / 2^(j+1))
    (e : x.testBit j = y.testBit j) : x / 2^j = y / 2^j := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at p
  have h : Columns.digit x j = Columns.digit y j := by
    rw [Columns.digit_bit,Columns.digit_bit,e]
  unfold Columns.digit at h
  omega

private theorem digits_lt {x y j : Nat} (p : x / 2^(j+1) = y / 2^(j+1))
    (e : x.testBit j = false) (f : y.testBit j = true) : x < y := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at p
  have h := Columns.digit_bit x j
  have k := Columns.digit_bit y j
  rw [e] at h
  rw [f] at k
  simp only [Columns.digit,Bool.false_eq_true,ite_false,ite_true] at h k
  exact Nat.lt_of_div_lt_div (c:=2^j) (by omega)

variable {w d i : Nat} {a b y n : Expr}

private theorem emit (hy : Ready w d y) (hn : Ready w d n) (hi : i < w) :
    Run w (d+1) (.cond a b y n) (.emit i (decide (a.val ≤ b.val)))
      ((Expr.cond a b y n).val.testBit i) := by
  by_cases e : a.val ≤ b.val
  · rw [decide_eq_true e,Expr.val,ite_eq_left e]
    exact .ask (by simp only [Reg.fits];omega) rfl (hy i hi) (answer ..)
  · rw [decide_eq_false e,Expr.val,ite_eq_right e]
    exact .ask (by simp only [Reg.fits];omega) rfl (hn i hi) (answer ..)

theorem Ready.cond (ha : Ready w d a) (hb : Ready w d b) (hy : Ready w d y)
    (hn : Ready w d n) (sa : a.val < 2^w) (sb : b.val < 2^w) :
    Ready w (d+1) (.cond a b y n) := by
  intro i hi
  have out := emit (a:=a) (b:=b) hy hn hi
  have loop (j : Nat) (hj : j ≤ w) (pref : a.val / 2^j = b.val / 2^j) :
      Run w (d+1) (.cond a b y n) (.cmp i j) ((Expr.cond a b y n).val.testBit i) := by
    induction j with
    | zero =>
      simp only [pow_zero,Nat.div_one] at pref
      rw [decide_eq_true pref.le] at out
      exact .go (by simp only [Reg.fits];omega) rfl out
    | succ j ih =>
      refine .ask (by simp only [Reg.fits];omega) rfl (ha j hj) ?_
      refine .ask (by simp only [Reg.fits];omega) rfl (hb j hj) ?_
      by_cases e : a.val.testBit j = b.val.testBit j
      · rw [ite_eq_left e]; exact ih (by omega) (digits_eq pref e)
      rw [ite_eq_right e]
      have h : decide (a.val ≤ b.val) = b.val.testBit j := by
        cases u : a.val.testBit j <;> cases v : b.val.testBit j
        · exact False.elim (e (u.trans v.symm))
        · exact decide_eq_true (digits_lt pref u v).le
        · exact decide_eq_false (digits_lt pref.symm v u).not_ge
        · exact False.elim (e (u.trans v.symm))
      exact h ▸ out
  exact .go (by simp only [Reg.fits];omega) rfl
    (loop w le_rfl ((Nat.div_eq_of_lt sa).trans (Nat.div_eq_of_lt sb).symm))

end Bloom.Search.RealSpace.Radical.Bits

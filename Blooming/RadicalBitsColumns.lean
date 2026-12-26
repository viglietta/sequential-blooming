import Blooming.RadicalSign

namespace Bloom.Search.RealSpace.Radical.Bits
namespace Columns
open Finset

def digit (v j : Nat) := v / 2^j % 2

theorem digit_bit (v j) : digit v j = if v.testBit j then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold digit
  split <;> simp_all

theorem expand (v j : Nat) :
    v % 2^(j+1) = v % 2^j + 2^j * digit v j := by
  rw [pow_succ, digit, ← Nat.mod_mul_right_div_self]
  have h := Nat.div_add_mod (v % (2^j*2)) (2^j)
  rw [Nat.mul_comm (2^j) 2, Nat.mod_mul_left_mod] at h
  rw [Nat.mul_comm (2^j) 2, Nat.add_comm]
  exact h.symm

theorem digits (v n : Nat) :
    (∑ j ∈ range n, if v.testBit j then 2^j else 0) = v % 2^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [sum_range_succ,ih,expand,digit_bit]
    split <;> simp

variable (x : Nat → Nat) (r j k : Nat)
def low := ∑ t ∈ range k, x t % 2^j
def count := ∑ t ∈ range k, digit (x t) j
def carry := low x j r / 2^j
def acc := carry x r j + count x j k

theorem low_expand : low x (j+1) k = low x j k + 2^j * count x j k := by
  simp only [low,count,expand,Finset.mul_sum,Finset.sum_add_distrib]

theorem low_div : low x (j+1) r / 2^j = acc x r j r := by
  rw [low_expand, Nat.add_mul_div_left _ _ (by positivity)]
  rfl

theorem carry_next : carry x r (j+1) = acc x r j r / 2 := by
  rw [← low_div,Nat.div_div_eq_div_mul,carry,pow_succ]

theorem carry_zero : carry x r 0 = 0 := by simp [carry,low,Nat.mod_one]

theorem incoming : carry x r j ≤ r := by
  unfold carry
  have h : low x j r ≤ r * 2^j := by
    simpa [low] using sum_le_card_nsmul (range r) (fun t => x t % 2^j) (2^j)
      (fun t _ => (Nat.mod_lt _ (by positivity)).le)
  exact (Nat.div_le_iff_le_mul_add_pred (by positivity)).mpr
    ((h.trans_eq (Nat.mul_comm _ _)).trans (Nat.le_add_right _ _))

theorem bound : acc x r j k ≤ r + k := by
  apply Nat.add_le_add (incoming ..)
  simpa [count] using sum_le_card_nsmul (range k) (fun t => digit (x t) j) 1
    (fun t _ => by unfold digit; omega)

theorem acc_start : acc x r j 0 = carry x r j := by simp [acc,count]

theorem acc_next :
    acc x r j (k+1) = acc x r j k + if (x k).testBit j then 1 else 0 := by
  rw [acc,acc,count,count,sum_range_succ,digit_bit (x k),← Nat.add_assoc]

theorem bit :
    (∑ t ∈ range r, x t).testBit j = decide (acc x r j r % 2 = 1) := by
  have e : (∑ t ∈ range r, x t) % 2^(j+1) = low x (j+1) r % 2^(j+1) := by
    unfold low
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ,sum_range_succ,Nat.add_mod,ih]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  rw [pow_succ] at e
  rw [Nat.testBit_eq_decide_div_mod_eq,← low_div,← Nat.mod_mul_right_div_self,
    e,Nat.mod_mul_right_div_self]

def rows (mul : Bool) (w : Nat) := if mul then w else 2
def row (mul : Bool) (a b i : Nat) : Nat :=
  if mul then if a.testBit i then b * 2^i else 0 else if i = 0 then a else b

theorem sum_rows (m : Bool) (w a b : Nat) (h : a < 2^w) :
    (∑ i ∈ range (rows m w), row m a b i) = if m then a*b else a+b := by
  cases m
  · simp [rows,row,sum_range_succ]
  · simp only [rows,row,ite_true]
    rw [Nat.mul_comm a, ← Nat.mod_eq_of_lt h, ← digits, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [digits,Nat.mod_eq_of_lt h]
    split <;> simp

end Columns
end Bloom.Search.RealSpace.Radical.Bits

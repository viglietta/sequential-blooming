import Blooming.PlanOrder
import Blooming.CompactBits

namespace Bloom.Plan
open Logic Target
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)

def denominator := K t * (120000000 * ((N t+1)*(N t+1)) + 1)

theorem stop_ratio (i : A) :
    pause t i = Rat.divInt (Spare.weight t i) (denominator t) := by
  rw [Rat.divInt_eq_div,pause,denominator,M,fifth,Logic.sq]
  push_cast
  congr 1
  ring

omit [DecidableEq A] in
theorem denom_size {k : Nat} (h : K t < 2^k) :
    denominator t < 2^(k+27+2*(N t+1)) := by
  let n := N t+1
  have nle : n ≤ 2^n := Nat.lt_two_pow_self.le
  have hv : n*n ≤ 2^(2*n) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul nle nle
  have e : 120000000 * (n*n) + 1 ≤ 2^27*2^(2*n) := by
    have j : 1 ≤ 2^(2*n) := Nat.one_le_two_pow
    norm_num
    omega
  rw [pow_add,pow_add (2:ℕ) k 27,mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le h e (by positivity)

theorem rational_bound {k a b : Nat} {x : ℚ} (e : x = Rat.divInt a b) (s : b < 2^k)
    (pk : 0 < k) (pos : 0 < (x:ℝ)) (lt : (x:ℝ) < 1) :
    x.num.natAbs < 2^k ∧ x.den < 2^k := by
  have q : 0 < x := by exact_mod_cast pos
  have z : x < 1 := by exact_mod_cast lt
  have D : x.den < 2^k := by
    rw [e,Rat.den_divInt]
    split
    · exact Nat.one_lt_two_pow pk.ne'
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) s
  refine ⟨lt_trans ?_ D,D⟩
  have r := (div_lt_iff₀ (show (0:ℚ) < x.den by exact_mod_cast x.den_pos)).mp
    (lt_of_eq_of_lt (Rat.num_div_den x) z)
  rw [one_mul] at r
  have nlt : x.num < (x.den:ℤ) := by exact_mod_cast r
  have := Rat.num_pos.mpr q
  omega

theorem stop_size (i : A) {k : Nat} (h : K t < 2^k)
    (pos : 0 < (pause t i:ℝ)) (lt : (pause t i:ℝ) < 1) :
    (pause t i).num.natAbs < 2^(k+27+2*(N t+1)) ∧
    (pause t i).den < 2^(k+27+2*(N t+1)) := by
  exact rational_bound (stop_ratio t i) (denom_size t h) (by omega) pos lt

theorem code_size {k n : Nat} (h : n < 2^k) (p : 0 < k) :
    (natural n).length ≤ 2*k+1 := by
  have l : n.log2 < k := by
    by_cases e : n = 0
    · subst n;exact p
    exact (Nat.log2_lt e).mpr h
  simp [natural]; omega

theorem word_size {k n : Nat} (j : Fin n) (z : ℚ) (ls : List (Fin n))
    (h : ls.length = n+1) (p : 0 < k) (lo : z.num.natAbs < 2^k) (hi : z.den < 2^k) :
    (label j z ls).length ≤ (n+3)*(2*(n+1).log2+3) + 4*k+3 := by
  let b := (n+1).log2+1
  have e : n+1 < 2^b := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have cost (l : List (Fin n)) :
      (l.flatMap fun i => natural i.val).length ≤ l.length*(2*b+1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have z := code_size (show i.val < 2^b by omega) (by unfold b;omega)
      omega
  have m := cost ls
  have v : 0 < b := Nat.succ_pos _
  have u := code_size (show j.val < 2^b by omega) v
  have y := code_size e v
  simp only [label,scalar,List.length_append,List.length_cons,h]
  have a := code_size lo p
  have c := code_size hi p
  rw [h] at m
  unfold b at *
  simp only [Nat.add_mul,Nat.mul_add] at m ⊢
  omega

end Bloom.Plan

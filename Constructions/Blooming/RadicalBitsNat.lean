import Blooming.RadicalSign

namespace Bloom.Search.RealSpace.Radical.Bits

inductive Expr
| lit (n : Nat)
| op (mul : Bool) (a b : Expr)
| cond (a b yes no : Expr)

namespace Expr

def val : Expr → Nat
  | lit n => n
  | op m a b => if m then a.val*b.val else a.val+b.val
  | cond a b y n => if a.val ≤ b.val then y.val else n.val

def depth : Expr → Nat
  | lit _ => 0
  | op _ a b => max a.depth b.depth + 1
  | cond a b y n => max (max a.depth b.depth) (max y.depth n.depth) + 1

def Small (w : Nat) : Expr → Prop
  | lit n => n < 2^w
  | op _ a b => a.Small w ∧ b.Small w
  | cond a b y n => a.Small w ∧ b.Small w ∧ y.Small w ∧ n.Small w

def Within (w : Nat) : Expr → Prop
  | lit n => n < 2^w
  | op m a b => (op m a b).val < 2^w ∧ a.Within w ∧ b.Within w
  | cond a b y n => (cond a b y n).val < 2^w ∧ a.Within w ∧ b.Within w ∧
      y.Within w ∧ n.Within w

variable {a : Expr} {u w d : Nat}

theorem Within.lt (h : a.Within w) : a.val < 2^w := by
  cases a with
  | lit => exact h
  | op | cond => exact h.1

theorem Within.mono (h : a.Within u) (e : u ≤ w) : a.Within w := by
  induction a <;> have hi := lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by decide : 0 < 2) e)
  case lit => exact hi
  case op m a b ha hb => exact ⟨hi,ha h.2.1,hb h.2.2⟩
  case cond a b y n ha hb hy hn => exact ⟨hi,ha h.2.1,hb h.2.2.1,hy h.2.2.2.1,hn h.2.2.2.2⟩
theorem Small.bound (h : a.Small u) (e : a.depth ≤ d) : a.Within (2^(u+d)) := by
  induction a generalizing d with
  | lit v =>
    have p : u+d < 2^(u+d) := Nat.lt_two_pow_self
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) ((Nat.le_add_right _ _).trans p.le))
  | op m a b ha hb =>
    simp only [depth] at e
    cases d with
    | zero => omega
    | succ d =>
      have l := ha h.1 (d:=d) (by omega)
      have r := hb h.2 (d:=d) (by omega)
      rw [← Nat.add_assoc,pow_succ,Nat.mul_two]
      refine ⟨?_,l.mono (Nat.le_add_right _ _),r.mono (Nat.le_add_right _ _)⟩
      rw [pow_add,val]
      split
      · exact Nat.mul_lt_mul_of_lt_of_lt l.lt r.lt
      · have p : 2 ≤ 2^(2^(u+d)) := Nat.one_lt_two_pow (by positivity)
        exact lt_of_lt_of_le (Nat.add_lt_add l.lt r.lt)
          ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ p))
  | cond a b y n ha hb hy hn =>
    simp only [depth] at e
    have l := ha h.1 (d:=d) (by omega)
    have r := hb h.2.1 (d:=d) (by omega)
    have t := hy h.2.2.1 (d:=d) (by omega)
    have f := hn h.2.2.2 (d:=d) (by omega)
    refine ⟨?_,l,r,t,f⟩
    rw [val]
    split
    · exact t.lt
    · exact f.lt

end Expr
end Bloom.Search.RealSpace.Radical.Bits

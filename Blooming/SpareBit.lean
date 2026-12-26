import Bloom.Digits
import Bloom.LogicScale

namespace Bloom.Spare
open Logic
variable {m : Nat} {A : Type}

def weight (t : Test m A) (a : A) := t.weight (.inr (.inr a))

structure Reserve (t : Test m A) (a : A) : Prop where
  enough : 2 ≤ weight t a
  off : ∀ b, ell t b = t.T → b.aux a = false

section Decimals
open Digits
variable {g c : Nat}

theorem suffix {I : Type} [DecidableEq I] (xs ys : Column.Table I) (i : I)
    (h : ∃ k ∈ ys, i ∈ k.labels) :
    10^xs.length ≤ Column.coeff (xs ++ ys) i := by
  induction xs with
  | nil => exact Column.coeff_positive ys i h
  | cons k xs ih =>
    rw [List.length_cons,Nat.pow_succ,List.cons_append]
    change _ ≤ k.labels.count i + 10 * Column.coeff (xs ++ ys) i
    omega

theorem gate_weight (F : CNF m g) (i j : Fin m) (v : Fin g) (b : Bool) :
    10^(2*m) ≤ weight (Digits.test F i j) (.inl (v,b)) := by
  let u : Var m g := .inr (.inr v)
  let x : List (Var m g) := (List.finRange m).map Sum.inl ++
    ((List.finRange m).map Sum.inl).map Sum.inr
  let z : List (Var m g) := ((List.finRange g).map Sum.inr).map Sum.inr
  have eq : variables m g = x ++ z := by simp [variables,x,z]
  have len : (x.map (testPair (c:=F.length))).length = 2*m := by
    simp [x];omega
  change 10^(2*m) ≤ Column.coeff (table F) (indicator (u,b))
  rw [table,eq,List.map_append,List.append_assoc,← len]
  apply suffix
  refine ⟨testPair u,List.mem_append_left _ (List.mem_map_of_mem ?_),?_⟩
  · simp [u,z]
  · cases b <;> simp [testPair]

def bit (p : Digits.Expr m) : Aux p.nodes p.cnf.length :=
  .inl (⟨0,p.nodes_pos⟩,false)

theorem bit_weight (p : Digits.Expr m) (i j : Fin m) :
    10^(2*m) ≤ weight (p.test i j) (bit p) :=
  gate_weight p.cnf i j ⟨0,p.nodes_pos⟩ false

theorem bit_off (p : Digits.Expr m) (i j : Fin m) (s : State m (Aux p.nodes p.cnf.length))
    (e : Logic.ell (p.test i j) s = (p.test i j).T) : s.aux (bit p) = false := by
  have y := (Digits.sound p.short s.X s.Y s.aux e).2.2
  have u := (models_unit (p.wire 0) true _).mp
    ((models_append (Digits.unit (p.wire 0) true) (p.rows p.wire 0) _).mp y).1
  rw [Digits.Expr.wire,dite_eq_left p.nodes_pos] at u
  let v : Fin p.nodes := ⟨0,p.nodes_pos⟩
  have r : s.aux (.inl (v,true)) = true := u
  have z := ((hit p.short s.X s.Y s.aux).mp e).1.2.2
  have t := congrFun z (v,false)
  change s.aux (bit p) = (s.aux (.inl (v,true)) == false) at t
  rw [t,r];rfl

theorem reserve (p : Digits.Expr m) (i j : Fin m) :
    Reserve (p.test i j) (bit p) := by
  have h : 10^1 ≤ 10^(2*m) := Nat.pow_le_pow_right (by decide) (by have := i.isLt;omega)
  exact ⟨Nat.le_trans (by decide : 2 ≤ 10^1) (Nat.le_trans h (bit_weight p i j)),bit_off p i j⟩

end Decimals
end Bloom.Spare

import Blooming.SignedLocalAgree

namespace Bloom.Compact
open SingleCut.Marked (valid)
open Logic (Word Reg Pair)

abbrev Node (m : Nat) := Word (m+2)
abbrev Net (m : Nat) := List (SingleCut.Marked.Node (Fin m))
abbrev Side (m n : Nat) := Sum (Pair n) (Sum (Pair m) Unit)
abbrev Aux (m n : Nat) := Sum (Side m n) (Sum (Side m n) (Sum (Pair (m+2)) Unit))

variable {m : Nat}
def first (m : Nat) : Fin (m+2) := 0
def second (m : Nat) : Fin (m+2) := Fin.succ 0
def pos (i : Fin m) : Fin (m+2) := i.succ.succ
def raw (x : Node m) : Word m := fun i => x (pos i)
def word (s d : Bool) (a : Word m) : Node m := Fin.cases s (Fin.cases d a)
def start (a : Word m) : Node m := word true false a
def stop (b : Word m) : Node m := word false true b
def plain (a : Word m) : Node m := word false false a

@[simp] theorem word_first (s d : Bool) (a : Word m) : word s d a (first m) = s := rfl
@[simp] theorem word_second (s d : Bool) (a : Word m) : word s d a (second m) = d := rfl
@[simp] theorem word_raw (s d : Bool) (a : Word m) : raw (word s d a) = a := rfl

theorem expand (x : Node m) : word (x (first m)) (x (second m)) (raw x) = x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

variable (G : Net m) (a b : Word m)
def Valid (x : Node m) : Prop :=
  valid G (raw x) ∧
  (x (first m) = true → x (second m) = false) ∧
  (x (first m) = true → raw x = a) ∧
  (x (second m) = true → raw x = b)

def adjacent (x y : Node m) : Prop :=
  Valid G a b x ∧ Valid G a b y ∧ (x = y ∨ Logic.Flip x y)

theorem valid_start (ha : valid G a) : Valid G a b (start a) := by
  simp [start,Valid,ha]

theorem valid_stop (hb : valid G b) : Valid G a b (stop b) := by
  simp [stop,Valid,hb]

theorem valid_plain (x : Word m) : Valid G a b (plain x) ↔ valid G x := by
  simp [Valid,plain]

theorem symmetric {x y : Node m} (e : adjacent G a b x y) : adjacent G a b y x := by
  refine ⟨e.2.1,e.1,?_⟩
  rcases e.2.2 with h|⟨i,k,r⟩
  · exact .inl h.symm
  exact .inr ⟨i,Ne.symm k,fun j z => (r j z).symm⟩

variable {G a b} {x : Node m}
theorem is_start (h : Valid G a b x) (e : x (first m) = true) : x = start a := by
  have t := expand x
  rw [e,h.2.1 e,h.2.2.1 e] at t
  exact t.symm

theorem is_stop (h : Valid G a b x) (e : x (second m) = true) : x = stop b := by
  have k : x (first m) = false := by
    cases u : x (first m)
    · rfl
    have := h.2.1 u
    exact e.symm.trans this
  have t := expand x
  rw [k,e,h.2.2.2 e] at t
  exact t.symm

theorem ne (a b : Word m) : stop b ≠ start a := fun h =>
  Bool.false_ne_true (congrFun h (first m))

end Bloom.Compact

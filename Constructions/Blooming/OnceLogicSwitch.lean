import Blooming.OnceLogicCompact
import Blooming.CompactFixed

namespace Bloom.Once.Switch
open SingleCut.Marked
open Compact (Net)
open Logic (Word)
variable {n : Nat}

abbrev width (n : Nat) := n+n+3
abbrev Input (n : Nat) := Word (width n)

def left (n : Nat) : Fin (width n) := 0
def right (n : Nat) : Fin (width n) := Fin.succ 0
def enabled (n : Nat) : Fin (width n) := Fin.succ (Fin.succ 0)
def plus (i : Fin n) : Fin (width n) := (i.castAdd n).succ.succ.succ
def minus (i : Fin n) : Fin (width n) := (i.natAdd n).succ.succ.succ
def wire (l : Lit (Fin n)) : Lit (Fin (width n)) :=
  (if l.2 then plus l.1 else minus l.1,true)

def lift : Node (Fin n) → Node (Fin (width n))
  | .orNode x y z => .orNode (wire x) (wire y) (wire z)
  | .andNode x y z => .andNode (wire x) (wire y) (wire z)

def switch (n : Nat) : Node (Fin (width n)) :=
  .orNode (left n,false) (right n,false) (enabled n,true)

def total (i : Fin n) : Node (Fin (width n)) :=
  .orNode (plus i,true) (minus i,true) (minus i,true)

def consistent (i : Fin n) : Node (Fin (width n)) :=
  .orNode (enabled n,false) (plus i,false) (minus i,false)

def network (G : Net n) : Net (width n) :=
  switch n :: ((List.finRange n).map total ++
    (List.finRange n).map consistent ++ G.map lift)

def pad (p q : Bool) : Input n :=
  Fin.cases p (Fin.cases q (Fin.cases false (fun _ => true)))

def choose (x : Word n) : Input n :=
  Fin.cases true (Fin.cases true (Fin.cases true fun i : Fin (n+n) =>
    if h : i.val < n then x ⟨i.val,h⟩ else !(x ⟨i.val-n,by omega⟩)))

@[simp] theorem choose_plus (x : Word n) (i : Fin n) : choose x (plus i) = x i := by
  simp [choose,plus,i.isLt]

@[simp] theorem choose_minus (x : Word n) (i : Fin n) : choose x (minus i) = !x i := by
  simp [choose,minus]

theorem paid {u : Input n} {x : Word n} (p : ∀ i, u (plus i) = x i)
    (q : ∀ i, u (minus i) = !x i) (v : Node (Fin n)) :
    inflow u (lift v) = inflow x v := by
  have h (l : Lit (Fin n)) : incoming u (wire l) = incoming x l := by
    obtain ⟨i,a⟩ := l
    cases a <;> simp [incoming,wire,p,q]
  cases v <;> simp only [lift,inflow,h]

theorem test (G : Net n) (u : Input n) :
    valid (network G) u ↔
      (2 ≤ inflow u (switch n)) ∧
      ((∀ i, 2 ≤ inflow u (total i)) ∧ ∀ i, 2 ≤ inflow u (consistent i)) ∧
      ∀ v ∈ G, 2 ≤ inflow u (lift v) := by
  simp only [valid,network,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    List.mem_finRange,true_implies]

theorem easy (G : Net n) (b : Bool) :
    valid (network G) (pad b (!b)) := by
  refine (test G _).mpr ⟨?_,⟨?_,?_⟩,?_⟩
  · have l : pad b (!b) (left n) = b := rfl
    have r : pad b (!b) (right n) = (!b) := rfl
    have e : pad b (!b) (enabled n) = false := rfl
    simp [switch,inflow,incoming,l,r,e]
    cases b <;> decide
  · intro i
    simp [total,inflow,incoming,pad,plus,minus]
  · intro i
    have e : pad b (!b) (enabled n) = false := rfl
    have p : pad b (!b) (plus i) = true := rfl
    have m : pad b (!b) (minus i) = true := rfl
    simp [consistent,inflow,incoming,p,m,e]
  · intro v _
    have on (l : Lit (Fin n)) : incoming (pad b (!b)) (wire l) = 1 := by
      cases h : l.2 <;> simp [wire,h,pad,incoming,plus,minus]
    cases v <;> simp only [lift,inflow,on] <;> decide

theorem decode (G : Net n) (u : Input n) (h : valid (network G) u)
    (x : u (left n) = true) (y : u (right n) = true) :
    valid G (fun i => u (plus i)) := by
  obtain ⟨c,⟨s,t⟩,r⟩ := (test G u).mp h
  have e : u (enabled n) = true := by
    cases a : u (enabled n) <;> simp [switch,inflow,incoming,x,y,a] at c ⊢
  have q (i : Fin n) : u (minus i) = !(u (plus i)) := by
    specialize s i
    specialize t i
    cases p : u (plus i) <;> cases m : u (minus i) <;>
      simp [total,consistent,inflow,incoming,p,m,e] at s t ⊢
  intro v hv
  rw [← paid (u:=u) (fun _ => rfl) q v]
  exact r v hv

theorem encode (G : Net n) (x : Word n) (h : valid G x) :
    valid (network G) (choose x) := by
  refine (test G _).mpr ⟨?_,⟨?_,?_⟩,?_⟩
  · have l : choose x (left n) = true := rfl
    have r : choose x (right n) = true := rfl
    have e : choose x (enabled n) = true := rfl
    simp [switch,inflow,incoming,l,r,e]
  · intro i
    cases e : x i <;> simp [total,inflow,incoming,e]
  · intro i
    have a : choose x (enabled n) = true := rfl
    cases e : x i <;> simp [consistent,inflow,incoming,a,e]
  · intro v hv
    rw [paid (choose_plus x) (choose_minus x)]
    exact h v hv

theorem exact (G : Net n) :
    Both (network G) (left n) (right n) ↔ ∃ x, valid G x := by
  constructor
  · rintro ⟨u,h,x,y⟩
    exact ⟨_,decode G u h x y⟩
  · rintro ⟨x,h⟩
    exact ⟨_,encode G x h,rfl,rfl⟩

def fixed (G : Net n) : Compact.Emit.Fixed :=
  ⟨_,network G,pad true false,pad false true,easy G true,easy G false⟩

end Bloom.Once.Switch

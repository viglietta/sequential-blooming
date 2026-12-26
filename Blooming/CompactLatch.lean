import Blooming.MarkedDistance
import SingleCut.Main

namespace Bloom.Compact.Latch
open SingleCut (Instance Reach Flip)
open SingleCut.Marked (valid pack extended inflow)
variable {n : Nat}

abbrev Signed (n : Nat) := SingleCut.Marked.Node (Fin n)
abbrev Index (n : Nat) := Sum (Fin n) Bool
def idx : Index n → Fin (n+2)
  | .inl i => pos i
  | .inr false => first n
  | .inr true => second n
def inv : Fin (n+2) → Index n :=
  Fin.cases (.inr false) (Fin.cases (.inr true) Sum.inl)

@[simp] theorem left (i : Index n) : inv (idx i) = i := by
  rcases i with i|b
  · rfl
  cases b <;> rfl

@[simp] theorem right (i : Fin (n+2)) : idx (inv i) = i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

def pull (x : Node n) := x ∘ idx
def push (u : Index n → Bool) := u ∘ inv
@[simp] theorem cancel (u : Index n → Bool) : pull (push u) = u := by
  funext i
  simp [pull,push]
@[simp] theorem unpack (x : Logic.Word n) (s d : Bool) : pull (word s d x) = pack x s d := by
  funext i
  rcases i with i|b
  · rfl
  cases b <;> rfl

def shift (l : Fin n × Bool) : Fin (n+2) × Bool := (pos l.1,l.2)
def rename : Signed n → Signed (n+2)
  | .orNode a b c => .orNode (shift a) (shift b) (shift c)
  | .andNode a b c => .andNode (shift a) (shift b) (shift c)

theorem rename_ok (x : Node n) (v : Signed n) :
    inflow x (rename v) = inflow (raw x) v := by cases v <;> rfl

variable (I : Instance n)
def forbid (n : Nat) : Signed (n+2) :=
  .orNode (first n,false) (second n,true) (second n,true)
def guard : Signed (n+2) :=
  .orNode (first n,true) (second n,false) (pos I.marked,!(I.start I.marked))
def net : Net (n+2) := forbid n :: guard I :: I.nodes.map rename
def entry := word false false I.start
def exit := word true true I.start
def mark (x : Logic.Word n) := x I.marked ≠ I.start I.marked
def ext := extended (valid I.nodes) (mark I)

theorem length : (net I).length = I.nodes.length+2 := by simp [net]

theorem first_law (x : Node n) :
    2 ≤ inflow x (forbid n) ↔ x (first n) = false ∨ x (second n) = true := by
  rw [← SingleCut.Marked.node_iff]
  simp [forbid,SingleCut.Marked.models,SingleCut.Marked.clauses,exists_or]

theorem second_law (x : Node n) :
    2 ≤ inflow x (guard I) ↔ x (first n) = true ∨ x (second n) = false ∨ mark I (raw x) := by
  rw [← SingleCut.Marked.node_iff]
  simp [guard,SingleCut.Marked.models,SingleCut.Marked.clauses,exists_or,mark,raw]
  all_goals cases x (pos I.marked) <;> cases I.start I.marked <;> simp

theorem legal (x : Node n) : valid (net I) x ↔ ext I (pull x) := by
  have old : valid (I.nodes.map rename) x ↔ valid I.nodes (raw x) := by
    simp [valid,rename_ok]
  change (∀ v ∈ forbid n :: guard I :: I.nodes.map rename, 2 ≤ inflow x v) ↔ _
  rw [List.forall_mem_cons,List.forall_mem_cons,first_law,second_law]
  change (_ ∧ _ ∧ valid (I.nodes.map rename) x) ↔ _
  rw [old]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

theorem entry_ok : valid (net I) (entry I) := by
  rw [legal,entry,unpack]
  exact (SingleCut.Marked.resting _ _).mpr I.legal
theorem exit_ok : valid (net I) (exit I) := by
  rw [legal,exit,unpack]
  exact (SingleCut.Marked.resting _ _).mpr I.legal

theorem forward {x y : Node n} (e : reversal (net I) x y) :
    Flip (ext I) (pull x) (pull y) := by
  obtain ⟨a,b,i,h,s⟩ := e
  refine ⟨(legal I x).mp a,(legal I y).mp b,inv i,by simp [pull,h],?_⟩
  intro j ne
  exact s (idx j) (fun k => ne (by rw [← k,left]))

theorem backward {x y : Index n → Bool} (e : Flip (ext I) x y) :
    reversal (net I) (push x) (push y) := by
  obtain ⟨a,b,i,h,s⟩ := e
  refine ⟨(legal I _).mpr (by rw [cancel];exact a),(legal I _).mpr (by rw [cancel];exact b),
    idx i,by simp [push,h],?_⟩
  intro j ne
  exact s (inv j) (fun k => ne (by rw [← k,right]))

theorem latch : I.canReverse ↔ Reach (reversal (net I)) (entry I) (exit I) := by
  change (∃ y, Reach (Flip (valid I.nodes)) I.start y ∧ mark I y) ↔ _
  rw [← SingleCut.Marked.reach_iff _ _ _ I.legal]
  constructor
  · intro p
    have rev (s : Bool) : push (pack I.start s s) = word s s I.start := by
      rw [← unpack]
      funext i
      simp [push,pull]
    have r := Reach.lift push (fun e => .single (backward I e)) p
    rw [rev,rev] at r
    exact r
  intro p
  have r := Reach.lift pull (fun e => .single (forward I e)) p
  rw [entry,exit,unpack,unpack] at r
  exact r

abbrev register := test (net I) (entry I) (exit I)
theorem graph : Logic.Graph (register I) (adjacent (net I) (entry I) (exit I))
    (start (entry I)) (stop (exit I)) :=
  Compact.graph _ _ _ (entry_ok I) (exit_ok I)
theorem answer : I.canReverse ↔ Puzzle (register I) :=
  (latch I).trans (Compact.reach_iff _ _ _ (entry_ok I) (exit_ok I))

end Bloom.Compact.Latch

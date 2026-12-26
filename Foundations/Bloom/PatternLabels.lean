import Bloom.Tree
import Bloom.Trace

namespace Bloom.Pattern
open Trace (Flag)
variable {n : Nat}

abbrev Hinge (n : Nat) := Sum Flag (Fin n)
abbrev Face (n : Nat) := Option (Hinge n)
abbrev H : Face n := none
abbrev label (s : Flag) : Face n := some (.inl s)
abbrev panel (i : Fin n) : Face n := some (.inr i)
abbrev I : Face n := label .V
abbrev W : Face n := label .guard

def flagId : Flag → Fin 16
  | .A => 0 | .a => 1 | .B => 2 | .b => 3 | .P => 4 | .C => 5 | .D => 6 | .d => 7
  | .E => 8 | .G => 9 | .Z => 10 | .T => 11 | .R => 12 | .V => 13 | .Q => 14 | .guard => 15

def named (i : Fin 16) : Flag :=
  [Flag.A,.a,.B,.b,.P,.C,.D,.d,.E,.G,.Z,.T,.R,.V,.Q,.guard][i.val]'i.isLt

@[simp] theorem named_id (s : Flag) : named (flagId s) = s := by cases s <;> rfl
@[simp] theorem id_named : ∀ i : Fin 16, flagId (named i) = i := by decide

def idx : Hinge n → Fin (n+16)
  | .inl h => ⟨n+(flagId h).val,by omega⟩
  | .inr i => ⟨i.val,by omega⟩

def readIdx (i : Fin (n+16)) : Hinge n :=
  if h : i.val < n then .inr ⟨i.val,h⟩ else .inl (named ⟨i.val-n,by omega⟩)

@[simp] theorem read_idx (h : Hinge n) : readIdx (idx h) = h := by
  cases h with
  | inl s =>
    have p : ¬ n + (flagId s).val < n := by omega
    simp [readIdx,idx,p]
  | inr a => simp [readIdx,idx]

@[simp] theorem idx_read (i : Fin (n+16)) : idx (readIdx i) = i := by
  unfold readIdx
  split
  · rfl
  · simp only [idx,id_named]; apply Fin.ext; simp; omega

@[simp] theorem idx_eq {h j : Hinge n} : idx h = idx j ↔ h = j :=
  ⟨fun p => by simpa using congrArg readIdx p,congrArg _⟩

def number : Face n → Fin (n+17)
  | none => 0
  | some h => (idx h).succ

def face : Fin (n+17) → Face n := Fin.cases none (fun i => some (readIdx i))

@[simp] theorem face_number (a : Face n) : face (number a) = a := by
  cases a <;> simp [number,face]

@[simp] theorem number_face (i : Fin (n+17)) : number (face i) = i := by
  cases i using Fin.cases <;> simp [number,face]

def F (m : Nat) (h : m ≤ n) : Face n :=
  if e : m = 0 then label .Q else panel ⟨m-1,by omega⟩

@[simp] theorem F_zero : F (n := n) 0 (by omega) = label .Q := rfl
@[simp] theorem F_succ (i : Fin n) : F (i.val+1) i.isLt = panel i := rfl

def parentFlag : Flag → Option Flag
  | .G => some .A
  | .a => some .G
  | .b | .E => some .B
  | .d => some .D
  | .R => some .P
  | .C => some .R
  | .T | .V => some .C
  | .Q => some .V
  | _ => none

def parent : Hinge n → Face n
  | .inl h => if h = .guard then F n (Nat.le_refl _) else (parentFlag h).map Sum.inl
  | .inr i => F i.val (Nat.le_of_lt i.isLt)

def fixedRoute : Flag → List Flag
  | .G => [.A,.G]
  | .a => [.A,.G,.a]
  | .b => [.B,.b]
  | .E => [.B,.E]
  | .d => [.D,.d]
  | .R => [.P,.R]
  | .C => [.P,.R,.C]
  | .T => [.P,.R,.C,.T]
  | .V => [.P,.R,.C,.V]
  | .Q => [.P,.R,.C,.V,.Q]
  | h => [h]

def segment : (m : Nat) → m ≤ n → List (Hinge n)
  | 0, _ => []
  | m+1, p => segment m (by omega) ++ [.inr ⟨m,p⟩]

@[simp] theorem segment_length (m : Nat) (p : m ≤ n) : (segment m p).length = m := by
  induction m <;> simp [segment, *]

def spine (m : Nat) (p : m ≤ n) : List (Hinge n) :=
  (fixedRoute .Q).map Sum.inl ++ segment m p

def route : Face n → List (Hinge n)
  | none => []
  | some (.inr i) => spine (i.val+1) i.isLt
  | some (.inl h) => if h = .guard then spine n (Nat.le_refl _) ++ [.inl h]
    else (fixedRoute h).map Sum.inl

@[simp] theorem route_F (m : Nat) (p : m ≤ n) : route (F m p) = spine m p := by
  cases m <;> rfl

theorem route_step (h : Hinge n) : route (some h) = route (parent h) ++ [h] := by
  cases h with
  | inl f =>
    cases f <;> try rfl
    change spine n _ ++ _ = route (F n (Nat.le_refl _)) ++ _
    rw [route_F]
  | inr i =>
    rw [parent,route_F,route,spine,segment,spine,List.append_assoc]

def tree (n : Nat) : Tree (n+16) where
  parent i := number (parent (readIdx i))
  path f := (route (face f)).map idx
  root := by simp [face,route]
  step i := by simp only [face_number]; change (route (some (readIdx i))).map idx = _
               rw [route_step,List.map_append,List.map_singleton,idx_read]

@[simp] theorem tree_parent (h : Hinge n) :
    (tree n).parent (idx h) = number (parent h) := by simp [tree]

@[simp] theorem tree_path (f : Face n) :
    (tree n).path (number f) = (route f).map idx := by simp [tree]

end Bloom.Pattern

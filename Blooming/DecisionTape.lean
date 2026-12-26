import Blooming.SearchSyntax
import Blooming.SearchBatch

namespace Bloom.Search.Binary.Tape
open Complexity Gen
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionE.RegisteredPairMaps

variable {A : Type} {w : A → Word} {M : Machine}

def cell : Symbol → Word
  | .blank => [false,false]
  | .sep => [false,true]
  | .bit b => [true,b]

def stack (l : List Symbol) := l.flatMap cell

def record {k : Nat} (q : Fin k) (t : Complexity.Tape) : Word :=
  false :: pairWords (rep q.val) (pairWords (stack t.left) (stack t.right))

def data (c : Config M) := record c.state c.tape

theorem cell_inj : Function.Injective cell := by
  intro a b h
  cases a <;> cases b <;> simp_all [cell]

theorem stack_size (l : List Symbol) : (stack l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have size : (cell s).length = 2 := by cases s <;> rfl
    rw [stack,List.flatMap_cons,List.length_append,size,← stack,ih,List.length_cons,Nat.mul_succ]
    omega

theorem data_size (c : Config M) :
    (data c).length ≤ 2*M.states + 3 + 4*c.tape.size := by
  have := c.state.isLt
  simp only [data,record,List.length_cons,pairWords_length,stack_size,rep,
    List.length_replicate,Complexity.Tape.size]
  omega

theorem push {l : A → List Symbol} {s : A → Symbol}
    (u : Fast w (fun x => cell (s x))) (v : Fast w (fun x => stack (l x))) :
    Fast w (fun x => stack (s x :: l x)) := u.cat v

theorem pop {l : A → List Symbol} (u : Fast w (fun x => stack (l x))) :
    Fast w (fun x => stack ((l x).drop 1)) := by
  apply Fast.change (u.drop (Len.const 2))
  intro x
  cases l x with
  | nil => rfl
  | cons a l => cases a <;> rfl

theorem peek {l : A → List Symbol} (u : Fast w (fun x => stack (l x))) :
    Fast w (fun x => cell ((l x).headD .blank)) := by
  apply Fast.change ((u.eq (Fast.const [])).branch (Fast.const (cell .blank))
    (u.take (Len.const 2)))
  intro x
  cases l x with
  | nil => rfl
  | cons a l => cases a <;> rfl

theorem store {t : A → Complexity.Tape} {k : Nat} (q : Fin k)
    (l : Fast w (fun x => stack (t x).left)) (r : Fast w (fun x => stack (t x).right)) :
    Fast w (fun x => record q (t x)) :=
  (Fast.const [false]).cat ((Fast.const (rep q.val)).pair (l.pair r))

theorem input_cells (s : Word) :
    ((List.finRange s.length).flatMap fun j => [true] ++ (s.drop j.val).take 1) =
      stack (s.map Symbol.bit) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    change true :: a :: _ = true :: a :: _
    exact congrArg (List.cons true) (congrArg (List.cons a) ih)

theorem init_time (M : Machine) : PolyTime (fun s => data (Complexity.initial M s)) := by
  let n : Word → Nat := List.length
  have a := Fast.self (fun s : Word => s)
  have r := loop a.len ((Fast.const [true]).cat (((a.lift n).drop
    (idx (fun x => x) n)).take (Len.const 1)))
  have p : Fast (fun s => s) (fun s => stack (s.map Symbol.bit)) := r.change input_cells
  exact (store (t:=Complexity.Tape.ofInput) M.start (Fast.const []) p).done

variable (M) in
theorem read :
    Idx (@data M) (fun c => c.state) ∧
    Fast (@data M) (fun c => stack c.tape.left) ∧
    Fast (@data M) (fun c => stack c.tape.right) := by
  have a := (Fast.self (@data M)).drop (Len.const 1)
  have t := a.call secondWord_polyTime
  refine ⟨(a.call firstWord_polyTime).change ?_,
      (t.call firstWord_polyTime).change ?_, (t.call secondWord_polyTime).change ?_⟩
  all_goals intro x; simp [data,record]

end Bloom.Search.Binary.Tape

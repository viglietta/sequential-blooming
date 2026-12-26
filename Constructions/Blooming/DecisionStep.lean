import Blooming.DecisionTape

namespace Bloom.Search.Binary.Tape
open Complexity Gen
variable {A : Type} {w : A → Word} {M : Machine}

theorem dispatch {I : Type} [DecidableEq I] (l : List I) (cover : ∀ i, i ∈ l)
    (q : A → I) (test : ∀ i, Bit w (fun x => decide (q x = i)))
    (f : I → A → Word) (time : ∀ i, Fast w (f i)) :
    Fast w (fun x => f (q x) x) := by
  have go (z : List I) :
      ∃ g, Fast w g ∧ ∀ x, q x ∈ z → g x = f (q x) x := by
    induction z with
    | nil => exact ⟨_,Fast.const [],by simp⟩
    | cons i is ih =>
      obtain ⟨g,u,s⟩ := ih
      refine ⟨_,(test i).branch (time i) u,?_⟩
      intro x h
      by_cases e : q x = i
      · simp [e]
      · simpa [e] using s x ((List.mem_cons.mp h).resolve_left e)
  obtain ⟨g,u,s⟩ := go l
  exact u.change fun x => s x (cover _)

def localStep {k : Nat} (op : Instruction k) (t : Complexity.Tape) : Word :=
  match op with
  | .halt b => [true,b]
  | .step a d q => record q ((t.write a).move d)

def emit (c : Config M) := localStep (M.code c.state c.tape.read) c.tape

theorem left_move (a : Symbol) (t : Complexity.Tape) :
    (t.write a).move .left =
      ⟨t.left.drop 1, t.left.headD .blank :: a :: t.right.drop 1⟩ := by
  cases t with
  | mk l r => cases l <;> rfl

theorem local_time {k : Nat} (op : Instruction k) {t : A → Complexity.Tape}
    (l : Fast w (fun x => stack (t x).left))
    (r : Fast w (fun x => stack (t x).right)) :
    Fast w (fun x => localStep op (t x)) := by
  cases op with
  | halt b => exact Fast.const [true,b]
  | step a d q =>
    have c : Fast w (fun _ => cell a) := Fast.const _
    have rr := pop r
    have added := push (s:=fun _ => a) c rr
    cases d with
    | stay => exact store (t:=fun x => (t x).write a) q l added
    | right =>
      exact store (t:=fun x => ((t x).write a).move .right) q
        (push (s:=fun _ => a) c l) rr
    | left =>
      simp only [localStep,left_move]
      exact store (t:=fun x => ⟨(t x).left.drop 1,
        (t x).left.headD .blank :: a :: (t x).right.drop 1⟩) q
        (pop l) (push (peek l) added)

theorem step_time (M : Machine) : Fast (@data M) emit := by
  obtain ⟨q,l,r⟩ := read M
  have checkQ (i : Fin (M.states+1)) : Bit (@data M) (fun x => decide (x.state = i)) :=
    Idx.eq q (g:=fun _ => i) (Len.const i.val)
  have checkS (a : Symbol) : Bit (@data M) (fun x => decide (x.tape.read = a)) := by
    apply Fast.change ((peek r).eq (Fast.const (cell a)))
    intro x
    simp only [List.cons.injEq,and_true,decide_eq_decide]
    exact cell_inj.eq_iff
  refine dispatch (w:=@data M) (A:=Config M) (List.finRange (M.states+1)) List.mem_finRange
    (fun x => x.state) checkQ
    (fun i x => localStep (M.code i x.tape.read) x.tape) ?_
  intro i
  refine dispatch (w:=@data M) (A:=Config M) [.blank,.bit false,.bit true,.sep] ?_
    (fun x => x.tape.read) checkS
    (fun a x => localStep (M.code i a) x.tape) (fun a => local_time _ l r)
  intro a
  cases a with
  | bit b => cases b <;> simp
  | _ => simp

end Bloom.Search.Binary.Tape

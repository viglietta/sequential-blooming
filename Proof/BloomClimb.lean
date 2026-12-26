import BloomFields

namespace Bloom.Target.Syntax
open Search Search.Binary Search.Binary.Gen
open Complexity (pairWords)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredIteration (iter)
open ConvexUnfolding.SectionI.Reg (rep)
set_option maxRecDepth 6000

def parent (w : Word) : Parents (countN w) := (parseTail (countN w) (payload w)).parent

def state (w : Word) (j : Nat) := pairWords w (pairWords (rep j) (rep (2*(countN w-j))))
def atIndex (z : Word) := (firstWord (secondWord z)).length

def next (w : Word) (j : Nat) : Nat :=
  if j = 0 then 0 else
  min (number (iter afterHinge (j-1) (iter afterFace (countN w+1) (payload w)))).1 (countN w)

def advance (z : Word) :=
  (state (firstWord z) (next (firstWord z) (atIndex z))).take z.length

theorem at_state (w : Word) (j : Nat) : atIndex (state w j) = j := by
  simp only [atIndex,state,secondWord_pair,firstWord_pair,rep,List.length_replicate]

theorem next_ok (w : Word) (j : Face (countN w)) :
    next w j.val = (up (parent w) j).val := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    have h : up (parent w) i.succ = parent w i := rfl
    rw [h]
    simp only [next,Fin.val_succ,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,
      Nat.add_sub_cancel,parent,Raw.parent,hinge]
    rfl

theorem advance_ok (w : Word) (j : Face (countN w)) :
    advance (state w j.val) = state w (up (parent w) j).val := by
  have qw : firstWord (state w j.val) = w := firstWord_pair _ _
  rw [advance,qw,at_state,next_ok]
  apply List.take_of_length_le
  have h := (up (parent w) j).isLt
  simp only [state,pairWords,rep,List.length_append,List.length_cons,List.length_replicate]
  omega

theorem climb_ok (w : Word) (k : Nat) (j : Face (countN w)) :
    iter advance k (state w j.val) = state w (climb (parent w) k j).val := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [iter,advance_ok,ih,climb]

variable {A : Type} {w f : A → Word} {j : A → Nat}

private theorem diff {n : A → Nat} (p : Len w n) (q : Len w j) :
    Len w (fun x => n x - j x) :=
  (p.drop q).len.change fun _ => by simp [rep]

theorem state_time (p : Fast w f) (q : Len w j) :
    Fast w (fun x => state (f x) (j x)) :=
  p.pair (q.pair ((diff (n_time p) q).times 2))

theorem index_time (p : Fast w f) : Len w (fun x => atIndex (f x)) :=
  ((p.call secondWord_polyTime).call firstWord_polyTime).len

theorem next_time (p : Fast w f) (q : Len w j) :
    Len w (fun x => next (f x) (j x)) := by
  have k := n_time p
  have v := ((p.numTail.numTail.skip (p.numTail.capped p.len)).iter face_shrink
    (k.add (Len.const 1))).iter hinge_shrink (diff q (Len.const 1))
  apply ((q.eq (Len.const 0)).branch (Len.const 0) (v.capped k)).change
  intro x
  simp only [next,decide_eq_true_eq,rep,List.replicate_zero,List.replicate_eq_nil_iff]
  split <;> rfl

theorem advance_shrink : Shrink advance where
  time := by
    have p := Fast.self (id : Word → Word)
    have q := p.call firstWord_polyTime
    exact ((state_time q (next_time q (index_time p))).take p.len).done
  size z := by simp only [advance,List.length_take,min_le_left]

def report (w : Word) := (List.finRange (countN w+1)).flatMap fun i =>
  rep (climb (parent w) (countN w) i).val

theorem report_time : Fast id report := by
  have p := Fast.self (id : Word → Word)
  let n w := countN w+1
  have k := n_time p
  have step := (state_time (p.lift n) (idx id n)).iter advance_shrink (k.lift n)
  apply (loop (k.add (Len.const 1)) (index_time step)).change
  intro u
  simp only [report,id_eq,climb_ok,at_state]

theorem report_ok (u : Word) : report u = [] ↔ rooted (decode u).raw.parent := by
  change report u = [] ↔ rooted (parent u)
  simp only [report,List.flatMap_eq_nil_iff,rep,List.replicate_eq_nil_iff,
    List.mem_finRange,forall_const,rooted,Fin.ext_iff,Fin.val_zero]

end Bloom.Target.Syntax

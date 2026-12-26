import Blooming.SearchNumbers

namespace Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding.SectionF.RegisteredIteration
variable {A : Type} {w f : A → Word} {n : A → Nat}

def more3 (v : Word) := (scalar (scalar (scalar v).2).2).2

theorem more3_shrink : Shrink more3 where
  time := (Fast.self (fun x => x)).after.after.after.done
  size v := le_trans (after_small _) (le_trans (after_small _) (after_small v))

theorem Fast.skip (h : Fast w f) (l : Len w n) :
    Fast w (fun x => Binary.skip (n x) (f x)) := by
  have eq (k : Nat) (v : Word) : ConvexUnfolding.SectionF.RegisteredIteration.iter more3 k v = Binary.skip k v := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => exact ih _
  exact (h.iter more3_shrink l).change (fun _ => eq _ _)

def afterFace (v : Word) := (scalar (more3 v)).2
def afterHinge (v : Word) := more3 (number v).2

theorem face_shrink : Shrink afterFace where
  time := (Fast.self (fun x => x)).after.after.after.after.done
  size v := le_trans (after_small _) (more3_shrink.size v)
theorem hinge_shrink : Shrink afterHinge where
  time := (Fast.self (fun x => x)).numTail.after.after.after.done
  size v := le_trans (more3_shrink.size _) (by simp [number])

theorem remaining {X : Type} (get : Word → X × Word) (k : Nat) (v : Word) :
    (readMany get k v).2 = iter (fun w => (get w).2) k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => exact ih _

theorem fetch {X : Type} (get : Word → X × Word) (k : Nat) (v : Word) (i : Fin k) :
    (readMany get k v).1 i = (get (iter (fun w => (get w).2) i.val v)).1 := by
  induction k generalizing v with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih _ i

theorem faces (k : Nat) (v : Word) :
    (readMany readFace (k+1) v).2 = iter afterFace (k+1) v := remaining _ _ _

theorem plane (k : Nat) (v : Word) (i : Face k) :
    (parseTail k v).planes i = (readFace (iter afterFace i.val v)).1 :=
  fetch readFace (k+1) v i

theorem hinge (k : Nat) (v : Word) (i : Fin k) :
    (parseTail k v).joints i =
      (readHinge k (iter afterHinge i.val (iter afterFace (k+1) v))).1 :=
  fetch (readHinge k) k ((readMany readFace (k+1) v).2) i |>.trans (by rw [faces]; rfl)

theorem parse_start :
    Fast (fun w => w) (fun w => skip (min (number (number w).2).1 w.length) (number (number w).2).2) :=
  let v := Fast.self (fun w => w)
  v.numTail.numTail.skip (v.numTail.capped v.len)

end Bloom.Search.Binary.Gen

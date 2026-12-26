import Blooming.SearchHinge
import Blooming.SearchBatch

namespace Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding.SectionE.RegisteredPairMaps

variable {A : Type} {w : A → Word} {n : A → Nat}
   {r : ∀ x, Raw (n x)} {s : ∀ x, Pose (n x)} {i : ∀ x, Fin (n x)}

def framed (u : Word) := [true] ++ pairWords u []

theorem packed (l : List Word) : pack l = l.flatMap framed := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp [pack,List.flatMap_cons,framed,pairWords,List.append_assoc,ih]

theorem Fast.frame {q : A → Word} (u : Fast w q) :
    Fast w (fun x => framed (q x)) :=
  (Fast.const [true]).cat (u.pair (Fast.const []))

theorem Source.row (e : Source w r) (b : Mask w s) (a : Idx w i)
    {f : ∀ x, Face (n x)} (p : Idx w f) (m : Mode) :
    Fast w (fun x => (List.finRange (n x + 1)).flatMap fun g =>
      framed (question (r x).data (interval (n x) ++ every normalize ++
        both (fun d => both (fun l => every (localEquations (r x) (s x) (i x) d l))) ++
        reading m (f x) g))) := by
  let k x := n x + 1
  exact loop (e.width.add (Len.const 1)) (Fast.frame
    (Source.system (w:=more w k) (n:=fun x : Mark k => n x.1)
      (r:=fun x => r x.1) (s:=fun x => s x.1) (i:=fun x => i x.1)
      (f:=fun x => f x.1) (g:=fun x => x.2)
      (e.via Sigma.fst (outer w k)) (b.lift k) (a.lift k) (p.lift k) (idx w k) m))

theorem Source.questions (e : Source w r) (b : Mask w s) (a : Idx w i) (m : Mode) :
    Fast w (fun x => batch m (r x) (s x) (i x)) := by
  let k x := n x + 1
  apply Fast.change (loop (e.width.add (Len.const 1))
    (Source.row (w:=more w k) (n:=fun x : Mark k => n x.1)
      (r:=fun x => r x.1) (s:=fun x => s x.1) (i:=fun x => i x.1)
      (f:=fun x => x.2)
      (e.via Sigma.fst (outer w k)) (b.lift k) (a.lift k) (idx w k) m))
  intro x
  simp only [batch,packed,formulas,List.flatMap_map,List.flatMap_assoc]

theorem cap {l : A → Nat} (u : Len w l) :
    Len w (fun x => limit (l x)) :=
  let one := u.add (Len.const 1)
  let size := u.add (((Len.times 1090 u).add (Len.const 170)).mul
    ((Len.times 13 u).add (Len.const 18)))
  (one.mul one).mul ((Len.times 2 size).add (Len.const 2))

end Bloom.Search.Binary.Gen

import Blooming.SearchSkip
import Blooming.SearchRat
import Blooming.SearchRequest

namespace Bloom.Search.Binary.Gen
open Complexity Bridge ConvexUnfolding.SectionF.RegisteredIteration
variable {A : Type} {w v : A → Word} {n : A → Nat}

def tripleQ (d : Tuple) := (List.finRange 3).flatMap fun i => rational (d i)

theorem table_shape {k : Nat} (r : Raw k) :
    header r.data =
      unary k ++ (((List.finRange (k+1)).flatMap fun i => tripleQ (r.planes i).1) ++
      ((List.finRange (k+1)).flatMap fun i => rational (r.planes i).2) ++
      ((List.finRange k).flatMap fun i => tripleQ (r.joints i).2)) := by
  simp only [header,fields,values,List.flatMap_append,List.flatMap_map,
    List.product,List.flatMap_assoc,tripleQ,Raw.data]

theorem triple_time (h : Fast w v) :
    Fast w (fun x => tripleQ (readMany scalar 3 (v x)).1) := by
  have eq (p : Word) : tripleQ (readMany scalar 3 p).1 =
      rational (scalar p).1 ++ rational (scalar (scalar p).2).1 ++
      rational (scalar (scalar (scalar p).2).2).1 := by
    unfold tripleQ
    rw [List.append_assoc]
    change _ ++ (_ ++ (_ ++ [])) = _
    rw [List.append_nil]
    rfl
  exact ((h.scalar.cat h.after.scalar).cat h.after.after.scalar).change fun _ => (eq _).symm

theorem table_assembled (k : Nat) (u : Word) :
    header (parseTail k u).data =
      unary k ++ (((List.finRange (k+1)).flatMap fun i =>
        tripleQ (readMany scalar 3 (ConvexUnfolding.SectionF.RegisteredIteration.iter
          afterFace i.val u)).1) ++
      ((List.finRange (k+1)).flatMap fun i => rational (scalar
        (more3 (iter afterFace i.val u))).1) ++
      ((List.finRange k).flatMap fun i => tripleQ (readMany scalar 3
        (number (iter afterHinge i.val (iter afterFace (k+1) u))).2).1)) := by
  have e1 (w : Word) : (readFace w).1.1 = (readMany scalar 3 w).1 := rfl
  have e2 (w : Word) : (readFace w).1.2 = (scalar (more3 w)).1 := by
    simp only [readFace,remaining]
    congr 2
  have e3 (w : Word) : (readHinge k w).1.2 = (readMany scalar 3 (number w).2).1 := rfl
  simp only [table_shape,plane,hinge,e1,e2,e3]

theorem Fast.table (h : Fast w v) (l : Len w n) :
    Fast w (fun x => header (parseTail (n x) (v x)).data) := by
  let k x := n x + 1
  have z := l.add (Len.const 1)
  have planeStart := (h.lift k).iter face_shrink (idx w k)
  have planes := loop z (triple_time planeStart)
  have offsets := loop z planeStart.after.after.after.scalar
  have hingeStart := ((h.iter face_shrink z).lift n).iter hinge_shrink (idx w n)
  have points := loop l (triple_time hingeStart.numTail)
  apply Fast.change (l.code.cat ((planes.cat offsets).cat points))
  intro x
  exact (table_assembled (n x) (v x)).symm

theorem source (h : Fast w v) (l : Len w n) :
    Source w (fun x => parseTail (n x) (v x)) where
  width := l
  table := h.table l
  parent p hp j hj := by
    have u := l.via p hp
    have tail := (h.via p hp).iter face_shrink (Len.add u (Len.const 1))
    apply Fast.change ((tail.iter hinge_shrink hj).capped u)
    intro x
    simp only [Raw.parent,hinge]
    rfl

theorem actual : Source (fun x => x) (fun x => (parse x).2) :=
  source parse_start (n:=fun x => (parse x).1) ⟨_,Driver.width_time,fun _ => rfl⟩

end Bloom.Search.Binary.Gen

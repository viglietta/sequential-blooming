import BloomTree
import Blooming.ScaleWordRead

namespace Bloom.Target.Syntax
open Search Search.Binary Search.Binary.Gen
open ConvexUnfolding.SectionF.RegisteredIteration (iter)
open Plan.EmitPlane (number_time)
set_option maxRecDepth 6000
variable {A : Type} {w f : A → Word} {n : A → Nat}

theorem scalar_time (h : Fast w f) : Fast w (fun x => Target.scalar (Binary.scalar (f x)).1) :=
  (Dilate.read_q h).print

theorem point_time (h : Fast w f) : Fast w (fun x => Target.point (readPoint (f x))) :=
  ((scalar_time h).cat (scalar_time h.after)).cat (scalar_time h.after.after)

theorem triple_time (h : Fast w f) :
    Fast w (fun x => triple (readMany Binary.scalar 3 (f x)).1) := by
  apply (point_time h).change
  intro x
  simp only [triple,List.finRange_succ,List.finRange_zero,List.flatMap_cons,List.flatMap_nil,
    List.map_nil,List.map_cons,List.append_nil,List.append_assoc,Target.point]
  rfl

private theorem triple_tail (v : Word) :
    (readMany Binary.scalar 3 v).2 = (Binary.scalar (Binary.scalar (Binary.scalar v).2).2).2 := by
  rw [remaining]
  simp only [iter]

theorem face_time (h : Fast w f) :
    Fast w (fun x => faceWord (readFace (f x)).1) := by
  apply ((triple_time h).cat (scalar_time h.after.after.after)).change
  intro x
  simp only [faceWord,readFace,triple_tail]

theorem hinge_time (h : Fast w f) (l : Len w n) :
    Fast w (fun x => hingeWord (readHinge (n x) (f x)).1) :=
  (number_time (h.capped l)).cat (triple_time h.numTail)

theorem table_time (h : Fast w f) (l : Len w n) :
    Fast w (fun x => table (parseTail (n x) (f x))) := by
  let k x := n x + 1
  have z := l.add (Len.const 1)
  have planeStart := (h.lift k).iter face_shrink (idx w k)
  have hingeStart := ((h.iter face_shrink z).lift n).iter hinge_shrink (idx w n)
  apply ((loop z (face_time planeStart)).cat
    (loop l (hinge_time hingeStart (l.lift n)))).change
  intro x
  simp only [table,plane,hinge]

theorem vertex_time (h : Fast w f) (l : Len w n) :
    Fast w (fun x => (vertices (n x) (f x)).flatMap Target.point) := by
  have p := (h.lift n).skip (idx w n)
  apply (loop l (point_time p)).change
  intro x
  simp only [vertices,List.flatMap_map]

theorem n_time (h : Fast w f) : Len w (fun x => countN (f x)) := h.capped h.len

theorem reencode : Fast id (fun x : Word => (decode x).word) := by
  have h := Fast.self (id : Word → Word)
  have l := n_time h
  have m : Len id countV := h.numTail.capped h.len
  have b : Fast id body := h.numTail.numTail
  have size : Len id (fun x => (vertices (countV x) (body x)).length) :=
    m.change fun _ => by simp [vertices]
  exact (number_time l).cat ((number_time size).cat
    ((vertex_time b m).cat (table_time (b.skip m) l)))

end Bloom.Target.Syntax

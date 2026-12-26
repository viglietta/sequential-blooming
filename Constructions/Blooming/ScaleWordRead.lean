import Blooming.EmitPlaneField
import Blooming.SearchSkip

namespace Bloom.Dilate
open Search.Binary Search.Binary.Gen Plan.EmitPlane
open ConvexUnfolding.SectionI.Reg4 (normW_polyTime)
noncomputable section
variable {X : Type} {w v : X → Word} {n : X → Nat} {d : ∀ x, Target.Drawing (n x)}

theorem read_q (h : Fast w v) : Q w (fun x => (scalar (v x)).1) := by
  have k := h.tail.numTail.numBits
  have r := h.sign.pair (h.tail.numBits.pair k)
  apply Fast.change (k.emptyValue.branch
    (Fast.const (ConvexUnfolding.SectionI.Reg.ratWord 0)) (r.call normW_polyTime))
  intro x
  simp only [decide_eq_true_eq]
  exact norm_ok _

theorem split_word {k : Nat} (a : Target.Drawing k) :
    a.word = Target.natural k ++ (Target.natural a.vertices.length ++
      (a.vertices.flatMap Target.point ++ tail a.packet)) := by
  simp only [Target.Drawing.word,Target.code,List.append_assoc]
  rfl

theorem hinge_count (h : Fast w (fun x => (d x).word)) : Len w n := by
  apply Fast.change (h.capped h.len)
  intro x
  have e := congrArg number (split_word (d x))
  have l := (drawing_header (d x)).1.trans (drawing_header (d x)).2
  rw [number_read] at e
  simp only [e,min_eq_left l]

theorem vertex_count (h : Fast w (fun x => (d x).word)) :
    Len w (fun x => (d x).vertices.length) := by
  apply Fast.change (h.numTail.capped h.len)
  intro x
  have l : (d x).vertices.length ≤ (d x).word.length := by
    have v := point_size (d x).vertices
    rw [split_word]
    simp only [List.length_append]
    omega
  have e := congrArg number (split_word (d x))
  rw [number_read] at e
  simp only [e,number_read,min_eq_left l]

theorem body (h : Fast w (fun x => (d x).word)) :
    Fast w (fun x => (d x).vertices.flatMap Target.point ++ tail (d x).packet) := by
  apply h.numTail.numTail.change
  intro x
  simp only [split_word,number_read]

theorem raw (h : Fast w (fun x => (d x).word)) :
    Fast w (fun x => tail (d x).packet) :=
  ((body h).skip (vertex_count h)).change fun _ => skip_read _ _

private def readVertex (u : Word) : Target.PointQ :=
  ((scalar u).1,(scalar (scalar u).2).1,(scalar (scalar (scalar u).2).2).1)

private theorem skip_get (xs : List Target.PointQ) (u : Word) (i : Fin xs.length) :
    readVertex (skip i.val (xs.flatMap Target.point ++ u)) = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,skip,List.flatMap_cons,Target.point,List.append_assoc,
        readVertex,scalar_read,List.get_cons_zero]
    | succ i =>
      simp only [Fin.val_succ,skip,List.flatMap_cons,Target.point,List.append_assoc,
        scalar_read]
      exact ih i

theorem vertex_q (h : Fast w (fun x => (d x).word)) (i : ∀ x, Fin (d x).vertices.length)
    (hi : Len w (fun x => (i x).val)) :
    Q w (fun x => ((d x).vertices.get (i x)).1) ∧
    Q w (fun x => ((d x).vertices.get (i x)).2.1) ∧
    Q w (fun x => ((d x).vertices.get (i x)).2.2) := by
  have v := (body h).skip hi
  have e (x : X) := skip_get (d x).vertices (tail (d x).packet) (i x)
  simp only [← e]
  exact ⟨read_q v,read_q v.after,read_q v.after.after⟩

end
end Bloom.Dilate

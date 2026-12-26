import BloomLogic

namespace Bloom.Checking.Validation
open Bloom Spatial Search.Binary Search.Binary.Gen Search.Binary.Turn Plan.EmitPlane
open Geometry
open Complexity (pairWords)
open ConvexUnfolding.SectionI.Reg (rep)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
noncomputable section
set_option maxHeartbeats 120000
set_option maxRecDepth 8000

variable {X Y : Type} {w : X → Word} {v : Y → Word} {n : X → Nat}
  {a : ∀ x, Scheme (n x)}

open Bloom.Checking.Sampling
open ConvexUnfolding.SectionF.RegisteredIteration (iter)

abbrev Table (w : X → Word) {n : X → Nat} (a : ∀ x, Scheme (n x)) :=
  Fast w (fun x => (a x).word)

namespace Table
variable (h : Table w a)
include h

omit h in
private theorem split_word {k : Nat} (a : Scheme k) :
    a.word = Target.natural k ++ (Target.natural a.vertices.length ++
      (a.vertices.flatMap Target.point ++ Search.Binary.tail a.packet)) := by
  simp only [Scheme.word,Target.code,List.append_assoc]
  rfl

theorem hinges : Len w n := by
  apply Fast.change (h.capped h.len)
  intro x
  have e := congrArg number (split_word (a x))
  rw [number_read] at e
  have l : n x ≤ (a x).word.length := by
    have u := values_bound (a x).packet
    change _ ≤ (Target.natural (n x) ++ Target.natural (a x).vertices.length ++
      (a x).vertices.flatMap Target.point ++ supports (a x).packet ++
      Search.Binary.hinges (a x).packet).length
    simp only [List.length_append]
    omega
  simp only [e,min_eq_left l]

theorem faces : Len w (fun x => n x+1) := h.hinges.add (Len.const 1)

theorem vertices : Len w (fun x => (a x).vertices.length) := by
  apply Fast.change (h.numTail.capped h.len)
  intro x
  have l : (a x).vertices.length ≤ (a x).word.length := by
    have v := point_size (a x).vertices
    rw [split_word]
    simp only [List.length_append]
    omega
  have e := congrArg number (split_word (a x))
  rw [number_read] at e
  simp only [e,number_read,min_eq_left l]

theorem data : Fast w (fun x => (a x).vertices.flatMap Target.point ++
    Search.Binary.tail (a x).packet) := by
  apply h.numTail.numTail.change
  intro x
  simp only [split_word,number_read]

theorem raw : Fast w (fun x => Search.Binary.tail (a x).packet) :=
  (h.data.skip h.vertices).change fun _ => skip_read _ _

omit h in
private theorem one {q : X → ℚ} {f : X → Word}
    (b : Fast w (fun x => Target.scalar (q x) ++ f x)) : Q w q ∧ Fast w f := by
  have r := Dilate.read_q b
  have t := b.after
  simp only [scalar_read] at r t
  exact ⟨r,t⟩

omit h in
private theorem three {p : X → Target.PointQ} {f : X → Word}
    (b : Fast w (fun x => Target.point (p x) ++ f x)) : PointQ w p ∧ Fast w f := by
  simp only [Target.point,List.append_assoc] at b
  obtain ⟨k,l⟩ := one b
  obtain ⟨g,z⟩ := one l
  obtain ⟨s,t⟩ := one z
  exact ⟨⟨k,g,s⟩,t⟩

omit h in
private theorem readVertex (xs : List Target.PointQ) (u : Word) (i : Fin xs.length) :
    ∃ r, skip i.val (xs.flatMap Target.point ++ u) = Target.point (xs.get i) ++ r := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      exact ⟨xs.flatMap Target.point ++ u,by rw [List.flatMap_cons,List.append_assoc]; rfl⟩
    | succ i =>
      change ∃ r, skip (i.val + 1) _ = Target.point (xs.get i) ++ r
      simp only [skip,List.flatMap_cons,Target.point,List.append_assoc,scalar_read]
      simpa only [Target.point,List.append_assoc] using ih i

def xyz (p : Tuple) : Point := (p 0,p 1,p 2)

theorem vertex {i : ∀ x, Index (a x)} (u : Idx w i) :
    PointQ w (fun x => (a x).vertices.get (i x)) := by
  choose r hr using fun x => readVertex (a x).vertices (Search.Binary.tail (a x).packet) (i x)
  exact (three (f:=r) ((h.data.skip u).change hr)).1

omit h in
private theorem readThree {u : X → Word} (k : Fast w u) :
    PointQ w (fun x => xyz (readMany scalar 3 (u x)).1) := by
  have eq (t : Word) : xyz (readMany scalar 3 t).1 =
      ((scalar t).1,(scalar (scalar t).2).1,(scalar (scalar (scalar t).2).2).1) := by
    simp only [xyz,fetch,iter]
  simp only [eq]
  exact ⟨Dilate.read_q k,Dilate.read_q k.after,Dilate.read_q k.after.after⟩

theorem plane {f : ∀ x, Fin (n x+1)} (u : Idx w f) :
    PointQ w (fun x => xyz ((a x).planes (f x)).1) ∧
    Q w (fun x => ((a x).planes (f x)).2) := by
  have t := h.raw.iter face_shrink u
  have eq (x : X) : (a x).planes (f x) =
      (readFace (iter afterFace (f x).val (Search.Binary.tail (a x).packet))).1 := by
    rw [← Gen.plane (n x) _ (f x),parseTail_ok]
    rfl
  have r (t : Word) : (readFace t).1 =
      ((readMany scalar 3 t).1, (scalar (more3 t)).1) := by
    simp only [readFace,remaining]
    rfl
  simp only [eq,r]
  exact ⟨readThree t,Dilate.read_q t.after.after.after⟩

theorem pin {i : ∀ x, Fin (n x)} (u : Idx w i) :
    PointQ w (fun x => xyz ((a x).pin (i x))) := by
  have t := (h.raw.iter face_shrink h.faces).iter hinge_shrink u
  have eq (x : X) : (a x).pin (i x) =
      (readHinge (n x) (iter afterHinge (i x).val
        (iter afterFace (n x+1) (Search.Binary.tail (a x).packet)))).1.2 := by
    rw [← Gen.hinge (n x) _ (i x),parseTail_ok]
    rfl
  have r (n : Nat) (t : Word) : (readHinge n t).1.2 = (readMany scalar 3 (number t).2).1 := rfl
  simp only [eq,r]
  exact readThree t.numTail

theorem parent {i : ∀ x, Fin (n x)} (u : Idx w i) :
    Idx w (fun x => (a x).packet.tree.parent (i x)) := by
  have p := (source h.raw h.hinges).parent id (Fast.self w) i u
  simp only [id_eq,parseTail_ok] at p
  exact p

theorem pull (f : Y → X) (g : Fast v (fun y => w (f y))) :
    Table v (fun y => a (f y)) := h.via f g

theorem liftBy (m : X → Nat) : Table (more w m) (fun y => a y.1) := h.lift m

end Table

structure Vec (w : X → Word) (p : X → V) : Prop where
  one : Scalar w (fun x => (p x).1)
  two : Scalar w (fun x => (p x).2.1)
  three : Scalar w (fun x => (p x).2.2)

namespace Vec
variable {p q : X → V}

theorem point {f : X → Point} (h : PointQ w f) : Vec w (fun x => Sampling.real (f x)) :=
  ⟨Scalar.rational h.1,Scalar.rational h.2.1,Scalar.rational h.2.2⟩

theorem via (h : Vec w p) (f : Y → X) (g : Fast v (fun y => w (f y))) :
    Vec v (fun y => p (f y)) :=
  ⟨h.one.via f g,h.two.via f g,h.three.via f g⟩

theorem lift (h : Vec w p) (m : X → Nat) : Vec (more w m) (fun y => p y.1) :=
  h.via Sigma.fst (outer w m)

theorem inner (h : Vec w p) (g : Vec w q) : Scalar w (fun x => dot (p x) (q x)) :=
  ((h.one.mul g.one).add (h.two.mul g.two)).add (h.three.mul g.three)

theorem eq (h : Vec w p) (g : Vec w q) : Can w (fun x => p x = q x) :=
  ((h.one.eq g.one).and ((h.two.eq g.two).and (h.three.eq g.three))).change fun x => by
    simp [Prod.ext_iff]

theorem atCoord (h : Vec w p) (k : Fin 3) : Scalar w (fun x => coord k (p x)) := by
  by_cases b : k = 0
  · simp only [coord,ite_eq_left b]; exact h.one
  by_cases c : k = 1
  · simp only [coord,ite_eq_right b,ite_eq_left c]; exact h.two
  simp only [coord,ite_eq_right b,ite_eq_right c]
  exact h.three

end Vec

namespace Table
variable (h : Table w a)
include h

theorem corner {i : ∀ x, Index (a x)} (u : Idx w i) :
    Vec w (fun x => atV (a x) (i x)) := by
  have eq (x : X) : atV (a x) (i x) = Sampling.real ((a x).vertices.get (i x)) := by
    simp [atV,vertexAt,List.getD,(i x).isLt,Sampling.real,Target.real]
  simp only [eq]
  exact Vec.point (h.vertex u)

theorem valGap {p : X → V} (k : Vec w p) {f : ∀ x, Fin (n x+1)} (u : Idx w f) :
    Scalar w (fun x => gap (a x) (f x) (p x)) :=
  (Scalar.rational (h.plane u).2).sub ((Vec.point (h.plane u).1).inner k)

theorem inPoly {p : X → V} (k : Vec w p) : Can w (fun x => inside (a x) (p x)) := by
  unfold inside
  refine allFin h.faces ?_
  exact Scalar.zero.le ((h.liftBy _).valGap (k.lift _) (idx _ _))

theorem preserves {p q : X → V} (k : Vec w p) (l : Vec w q) :
    Can w (fun x => keeps (a x) (p x) (q x)) := by
  unfold keeps
  refine allFin h.faces ?_
  exact (((h.liftBy _).valGap (k.lift _) (idx _ _)).eq Scalar.zero).imp
    (((h.liftBy _).valGap (l.lift _) (idx _ _)).eq Scalar.zero)

end Table

end
end Bloom.Checking.Validation

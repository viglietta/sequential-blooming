import Blooming.EmitPlaneField

namespace Bloom.Plan.EmitPlane
open Pattern Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord ratWord_represents)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionF.SignedRationalField (ratAdd_polyTime ratSub_polyTime ratMul_polyTime)
open SectionF.SupportingPlaneProgram (Represents)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Target (PointQ)
noncomputable section
variable {X Y : Type} {w : X → Word} {v : Y → Word} {a b : X → ℚ} {n : X → Nat}

variable {r : ∀ x, Planes (n x)} {f g : ∀ x, Face (n x)}
    {t : ∀ x, Triple (n x)} {u z : X → PointQ}

structure Vector (w : X → Word) (u : X → PointQ) : Prop where
  fst : Q w (fun x => (u x).1)
  snd : Q w (fun x => (u x).2.1)
  thd : Q w (fun x => (u x).2.2)

theorem Vector.add (h : Vector w u) (k : Vector w z) : Vector w (fun x => u x + z x) :=
  ⟨h.fst.add k.fst,h.snd.add k.snd,h.thd.add k.thd⟩

theorem Vector.scale (s : Q w a) (h : Vector w u) : Vector w (fun x => a x • u x) :=
  ⟨s.mul h.fst,s.mul h.snd,s.mul h.thd⟩

theorem Vector.cross (h : Vector w u) (k : Vector w z) :
    Vector w (fun x => Planes.wedge (u x) (z x)) :=
  ⟨(h.snd.mul k.thd).sub (h.thd.mul k.snd),
   (h.thd.mul k.fst).sub (h.fst.mul k.thd),
   (h.fst.mul k.snd).sub (h.snd.mul k.fst)⟩

theorem Vector.dot (h : Vector w u) (k : Vector w z) :
    Q w (fun x => Raw.qdot (u x) (z x)) :=
  ((h.fst.mul k.fst).add (h.snd.mul k.snd)).add (h.thd.mul k.thd)

theorem Vector.print (h : Vector w u) : Fast w (fun x => Target.point (u x)) :=
  (h.fst.print.cat h.snd.print).cat h.thd.print

theorem vec_eq (u : PointQ) :
    (List.finRange 3).flatMap (fun i => Target.scalar (Raw.component u i)) = Target.point u := by
  simp only [List.finRange_succ,List.finRange_zero,List.flatMap_cons,List.flatMap_nil,
    List.map_nil,List.map_cons,List.append_nil,List.append_assoc,Target.point]
  rfl

theorem Vector.table (h : Vector w u) :
    Fast w (fun x => (List.finRange 3).flatMap
      (fun i => Target.scalar (Raw.component (u x) i))) :=
  h.print.change fun _ => (vec_eq _).symm

def plane {m : Nat} (s : Planes m) (j : Face m) : Word :=
  let p := s.normal j
  pairWords (ratWord p.1) (pairWords (ratWord p.2.1)
    (pairWords (ratWord p.2.2) (ratWord (s.offset j))))

def rows {m : Nat} (s : Planes m) :=
  encodeList ((List.finRange (m+17)).map fun i => plane s (face i))

def tape {m : Nat} (s : Planes m) := pairWords (rep m) (rows s)

abbrev Source (w : X → Word) (r : ∀ x, Planes (n x)) := Fast w (fun x => tape (r x))

abbrev Named (w : X → Word) (f : ∀ x, Face (n x)) :=
  Len w (fun x => (number (f x)).val)

structure Cursor (w : X → Word) (u : ∀ x, Triple (n x)) : Prop where
  fst : Named w (fun x => (u x).1)
  snd : Named w (fun x => (u x).2.1)
  thd : Named w (fun x => (u x).2.2)

theorem Source.size (h : Source w r) : Len w n :=
  (h.call firstWord_polyTime).change fun _ => firstWord_pair _ _

theorem Source.read (h : Source w r) (a : Named w f) :
    Vector w (fun x => (r x).normal (f x)) ∧ Q w (fun x => (r x).offset (f x)) := by
  have e : Fast w (fun x => plane (r x) (f x)) := by
    apply Fast.change (((h.call secondWord_polyTime).pair a).call nthWord_polyTime)
    intro x
    rw [tape,secondWord_pair,rows,nthWord_spec]
    simp [rep,List.getD_eq_getElem?_getD,
      (number (f x)).isLt]
  have a₁ := e.call firstWord_polyTime
  have tail := e.call secondWord_polyTime
  have a₂ := tail.call firstWord_polyTime
  have pair := tail.call secondWord_polyTime
  have a₃ := pair.call firstWord_polyTime
  have a₄ := pair.call secondWord_polyTime
  simp only [plane,firstWord_pair,secondWord_pair] at a₁ a₂ a₃ a₄
  exact ⟨⟨a₁,a₂,a₃⟩,a₄⟩

theorem Source.meet (h : Source w r) (p : Cursor w t) :
    Vector w (fun x => (r x).point (t x)) := by
  obtain ⟨u,a⟩ := h.read p.fst
  obtain ⟨y,b⟩ := h.read p.snd
  obtain ⟨z,c⟩ := h.read p.thd
  have l := y.cross z
  have det := u.dot l
  exact (((l.scale a).add ((z.cross u).scale b)).add ((u.cross y).scale c)).scale det.inv

end
end Bloom.Plan.EmitPlane

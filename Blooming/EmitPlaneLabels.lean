import Blooming.EmitPlaneIntersections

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

theorem Named.const (d : Len w n) (u : Trace.Flag) :
    Named w (fun _ => Pattern.label u : ∀ x, Face (n x)) :=
  (d.add (Len.const (flagId u).val)).add (Len.const 1)

theorem Named.base (n : X → Nat) : Named w (fun _ => Pattern.H : ∀ x, Face (n x)) :=
  Len.const 0

theorem Named.fin {i : ∀ x, Fin (n x + 17)}
    (a : Len w (fun x => (i x).val)) :
    Named w (fun x => face (i x)) :=
  a.change fun _ => by simp

theorem Named.strip {i : ∀ x, Fin (n x)}
    (a : Len w (fun x => (i x).val)) :
    Named w (fun x => panel (i x)) :=
  a.add (Len.const 1)

def labelAt (n a : Nat) := if a = 0 then n + 15 else a

theorem label_eq {k a : Nat} (h : a ≤ k) : (number (F a h)).val = labelAt k a := by
  cases a <;> rfl

theorem label_time {m : X → Nat} (a : Len w m) (d : Len w n) :
    Len w (fun x => labelAt (n x) (m x)) := by
  apply Fast.change ((a.eq (Len.const 0)).branch (d.add (Len.const 15)) a)
  intro x
  simp [labelAt,rep]
  split <;> rfl

theorem Named.link {m : X → Nat} (a : Len w m) (d : Len w n) (e : ∀ x, m x ≤ n x) :
    Named w (fun x => F (m x) (e x)) :=
  (label_time a d).change fun _ => by simp [label_eq]

theorem Named.parent (u : Trace.Flag) (d : Len w n) :
    Named w (fun _ => Pattern.parent (.inl u) : ∀ x, Face (n x)) := by
  by_cases h : u = .guard
  · simp only [Pattern.parent,h,ite_true]
    exact Named.link d d _
  simp only [Pattern.parent,h,ite_false]
  cases parentFlag u with
  | none => exact Named.base _
  | some flag => exact Named.const d flag

def chooseFlag (k i : Nat) (l : List (Fin 16)) :=
  l.foldr (fun j y => if i = k + j.val then
    (number (parent (n:=k) (.inl (named j)))).val else y) (labelAt k i)

theorem choose_left (k i : Nat) (h : i < k) (l : List (Fin 16)) :
    chooseFlag k i l = labelAt k i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have e : i ≠ k + j.val := by omega
    exact (ite_eq_right e).trans ih

theorem choose_right (k : Nat) (i : Fin 16) (l : List (Fin 16)) (h : i ∈ l) :
    chooseFlag k (k + i.val) l = (number (parent (n:=k) (.inl (named i)))).val := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    change (if k + i.val = k + j.val then _ else chooseFlag _ _ l) = _
    split
    · next e => rw [Fin.ext (Nat.add_left_cancel e)]
    · next e =>
      apply ih
      exact (List.mem_cons.mp h).resolve_left (fun r => e (by rw [r]))

theorem choose_time (d : Len w n) {i : X → Nat} (a : Len w i) (l : List (Fin 16)) :
    Len w (fun x => chooseFlag (n x) (i x) l) := by
  induction l with
  | nil => exact label_time a d
  | cons j l ih =>
    apply Fast.change ((a.eq (d.add (Len.const j.val))).branch
      (Named.parent (named j) d) ih)
    intro x
    dsimp only [chooseFlag,List.foldr_cons]
    by_cases e : i x = n x + j.val <;> simp [rep,e]

theorem parent_time {i : ∀ x, Fin (n x + 16)} (d : Len w n)
    (a : Len w (fun x => (i x).val)) : Named w (fun x => parent (readIdx (i x))) := by
  apply Fast.change (choose_time d a (List.finRange _))
  intro x
  dsimp only [readIdx]
  split
  · next h => rw [choose_left _ _ h,parent,label_eq]
  · next h =>
    let j : Fin 16 := ⟨(i x).val - n x,by omega⟩
    have u := choose_right (n x) j (List.finRange _) (List.mem_finRange j)
    rw [show n x + j.val = (i x).val by dsimp [j];omega] at u
    rw [u]

end
end Bloom.Plan.EmitPlane

import Blooming.SpareBit
import Bloom.LogicWalk

namespace Bloom.Spare
open Logic
variable {m : Nat} {A : Type} [DecidableEq A]
  {t : Test m A} {adj : Word m → Word m → Prop} {s f : Word m}
  {i : A} {a : A → Bool}

def keep (i : A) (a : A → Bool) : A → Bool := fun j => if j = i then true else a j

theorem flip (off : a i = false) : Flip (keep i a) a :=
  ⟨i,by simp [keep,off],fun j h => by simp [keep,h]⟩

theorem same_sum (xs : List A) (w : A → Nat) (ni : i ∉ xs) :
    sumBits xs w (keep i a) = sumBits xs w a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at ni
    change (if keep i a x then w x else 0) + sumBits xs w (keep i a) =
      (if a x then w x else 0) + sumBits xs w a
    rw [ih ni.2,keep,ite_eq_right (Ne.symm ni.1)]

theorem raise_sum (xs : List A) (w : A → Nat) (inList : i ∈ xs) (nd : xs.Nodup)
    (off : a i = false) :
    sumBits xs w (keep i a) = sumBits xs w a + w i := by
  induction xs with
  | nil => cases inList
  | cons x xs ih =>
    obtain ⟨ni,tn⟩ := List.nodup_cons.mp nd
    change (if keep i a x then w x else 0) + sumBits xs w (keep i a) =
      (if a x then w x else 0) + sumBits xs w a + w i
    by_cases e : x = i
    · subst x
      rw [same_sum xs w ni]
      simp [keep,off,Nat.add_comm]
    · have h : i ∈ xs := (List.mem_cons.mp inList).resolve_left (Ne.symm e)
      rw [ih h tn,keep,ite_eq_right e,Nat.add_assoc]

theorem excess (x : State m A) (off : x.aux i = false) :
    ell t {x with aux := keep i x.aux} = ell t x + weight t i := by
  unfold ell
  dsimp only
  rw [raise_sum _ _ (t.allAux i) t.nd off]
  simp only [Nat.add_assoc,weight]

theorem Reserve.limit (r : Reserve t i) (x : State m A) (e : ell t x = t.T) :
    t.T + weight t i ≤ K t := by
  have h := ell_le t {x with aux := keep i x.aux}
  rwa [excess x (r.off x e),e] at h

structure Prepared (t : Test m A) (f : Word m) (i : A) (a : A → Bool) : Prop where
  startOff : f t.first = false
  endOn : f t.second = true
  exactLoop : ell t (put true f f a) = t.T
  off : a i = false
  enough : 2 ≤ weight t i
  room : t.T + weight t i ≤ K t
  excess : ell t (put true f f (keep i a)) = t.T + weight t i
  clear : Edit t (put true f f (keep i a)) (put true f f a)
  exit : Exit t (put true f f a)

theorem Reserve.prepare (r : Reserve t i) (g : Graph t adj s f) (ne : f ≠ s)
    (check : ell t (put true f f a) = t.T) : Prepared t f i a := by
  have z : f t.first = false := by
    cases e : f t.first
    · rfl
    · exact False.elim (ne (g.uniqueStart g.finish e))
  have off : a i = false := r.off (put true f f a) check
  have e : ell t (put true f f (keep i a)) = t.T + weight t i := by
    exact (excess (t:=t) (put true f f a) off).trans (congrArg (· + weight t i) check)
  have ex : Exit t (put true f f a) :=
    (exit_iff g.bounds _).mpr ⟨rfl,imb_encode _,imb_encode _,check,by simp [put,encode,g.endBit]⟩
  have ord : Ordinary t (put true f f (keep i a)) := by
    apply (valid_put g.bounds ..).mpr
    change t.T ≤ ell t (put true f f (keep i a))
    rw [e]
    omega
  exact ⟨z,g.endBit,check,off,r.enough,r.limit _ check,e,
    ⟨ord,exit_ordinary ex,.inr (.inr (.inl ⟨rfl,rfl,rfl,flip off⟩))⟩,ex⟩

theorem Reserve.target (r : Reserve t i) (g : Graph t adj s f) (ne : f ≠ s) :
    ∃ a, Prepared t f i a := by
  obtain ⟨a,e⟩ := g.witness g.finish
  exact ⟨a,r.prepare g ne e⟩

end Bloom.Spare

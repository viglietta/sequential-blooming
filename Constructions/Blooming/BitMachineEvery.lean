import Blooming.BitMachineBoolean

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace

variable {X Y : Type} {w : X → Word} {v : Y → Word}
    {n : X → Nat} {tag : (x : X) → Fin (n x) → Word}

theorem Can.all (gen : Fast w (fun x => encodeList ((List.finRange (n x)).map (tag x))))
    {f : ((x : X) × Fin (n x)) → Prop}
    (h : Can (fun a : (x : X) × Fin (n x) => pairWords (w a.1) (tag a.1 a.2)) f) :
    Can w (fun x => ∀ i, f ⟨x,i⟩) :=
  (Can.any gen h.not).not.change fun _ => by simp

theorem list_bounded {A : Type} (f : List A → Prop) (k : Nat) :
    (∀ l, l.length ≤ k+1 → f l) ↔ f [] ∧ ∀ i l, l.length ≤ k → f (i::l) := by
  constructor
  · exact fun h => ⟨h [] (Nat.zero_le _),fun i l e => h (i::l) (Nat.succ_le_succ e)⟩
  rintro ⟨a,b⟩ (_|⟨i,l⟩) e
  · exact a
  · exact b i l (Nat.le_of_succ_le_succ e)

abbrev Address (n : X → Nat) := (x : X) × Fin (n x)

def appendAt (w : X → Word) (tag : (x : X) → Fin (n x) → Word) (a : Address n) :=
  pairWords (w a.1) (tag a.1 a.2)

theorem fstFast (w : X → Word) (tag : (x : X) → Fin (n x) → Word) :
    Fast (appendAt w tag) (fun a => w a.1) :=
  ⟨_,firstWord_polyTime,fun _ => firstWord_pair ..⟩

theorem sndFast (w : X → Word) (tag : (x : X) → Fin (n x) → Word) :
    Fast (appendAt w tag) (fun a => tag a.1 a.2) :=
  ⟨_,secondWord_polyTime,fun _ => secondWord_pair ..⟩

theorem Can.every (gen : Fast w (fun x => encodeList ((List.finRange (n x)).map (tag x))))
    (f : (x : X) → List (Fin (n x)) → Prop) (bound : Nat)
    (leaf : ∀ {Y : Type}, ∀ (v : Y → Word) (g : Y → X), Fast v (fun y => w (g y)) →
      ∀ l : List ((y : Y) → Fin (n (g y))), (∀ i ∈ l, Fast v (fun y => tag (g y) (i y))) →
        Can v (fun y => f (g y) (l.map fun i => i y))) :
    Can w (fun x => ∀ l, l.length ≤ bound → f x l) := by
  induction bound generalizing X with
  | zero =>
    exact (leaf w id (Fast.self w) [] (by simp)).change (fun x => by simp)
  | succ k ih =>
    have nil := leaf w id (Fast.self w) [] (by simp)
    have tail : Can (appendAt w tag)
        (fun a => ∀ l, l.length ≤ k → f a.1 (a.2::l)) := by
      refine ih (n:=fun a : Address n => n a.1) (tag:=fun a => tag a.1)
        (gen.via Sigma.fst (fstFast w tag)) (fun a l => f a.1 (a.2::l)) ?_
      intro Y v g read l ok
      refine leaf v (fun y => (g y).1) ((fstFast w tag).via g read)
        ((fun y => (g y).2)::l) ?_
      intro i h
      rcases List.mem_cons.mp h with rfl|h
      · exact (sndFast w tag).via g read
      exact ok _ h
    exact (nil.and (Can.all gen tail)).change (fun x => (list_bounded (f x) k).symm)

end Bloom.Search.Binary.Turn

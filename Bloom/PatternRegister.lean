import Bloom.PatternLabels
import Bloom.Logic

namespace Bloom.Pattern
open Logic (Test State Pair N)
open Trace (Flag View)
variable {m : Nat} {A : Type}

inductive Slot (m : Nat) (A : Type) where
  | X (i : Pair m)
  | Y (i : Pair m)
  | aux (i : A)
  | z
  deriving DecidableEq

def slots (t : Test m A) : List (Slot m A) :=
  (Logic.pairs m).map Slot.Y ++ [.z] ++ t.as.map Slot.aux ++ (Logic.pairs m).map Slot.X

theorem pairs_length (m : Nat) : (Logic.pairs m).length = 2*m := by
  suffices ∀ l : List (Fin m), (l.flatMap fun i => [(i,true),(i,false)]).length = 2*l.length by
    simpa [Logic.pairs] using this (List.finRange m)
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

theorem pairs_all (i : Pair m) : i ∈ Logic.pairs m := by
  obtain ⟨j,r⟩ := i
  cases r <;> apply List.mem_flatMap.mpr <;> exact ⟨j,List.mem_finRange _,by simp⟩

theorem pairs_nodup (m : Nat) : (Logic.pairs m).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => by simp,?_⟩
  apply (List.nodup_finRange m).imp
  intro i j h x hx y hy
  simp at hx hy
  grind

theorem slots_length (t : Test m A) : (slots t).length = N t := by
  simp only [slots,List.length_append,List.length_map,List.length_cons,List.length_nil,
    pairs_length,N]
  omega

theorem slots_all (t : Test m A) (s : Slot m A) : s ∈ slots t := by
  cases s <;> simp [slots,pairs_all,t.allAux]

private theorem mapped {X Y : Type} {l : List X} (h : l.Nodup) (f : X → Y)
    (inj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (inj _ _ eq)) h)

theorem slots_nodup (t : Test m A) : (slots t).Nodup := by
  have hx := mapped (pairs_nodup m) (Slot.X (A:=A)) (by simp)
  have hy := mapped (pairs_nodup m) (Slot.Y (A:=A)) (by simp)
  have ha := mapped t.nd (Slot.aux (m:=m)) (by simp)
  simp only [slots,List.nodup_append,hx,hy,ha]
  simp [List.mem_map]
  grind

def slotAt (t : Test m A) (i : Fin (N t)) := (slots t)[i.val]'(by rw [slots_length]; omega)

def value (b : State m A) : Slot m A → Bool
  | .X i => b.X i
  | .Y i => b.Y i
  | .aux i => b.aux i
  | .z => b.z

def assemble (v : Slot m A → Bool) : State m A :=
  ⟨fun i => v (.X i),fun i => v (.Y i),fun i => v (.aux i),v .z⟩

@[simp] theorem value_assemble (v : Slot m A → Bool) (s : Slot m A) :
    value (assemble v) s = v s := by cases s <;> rfl

@[simp] theorem assemble_value (b : State m A) : assemble (value b) = b := rfl

def physical (s : Slot m A) (r : Bool) := match s with
  | .z => r
  | _ => !r

@[simp] theorem invol (s : Slot m A) (r : Bool) : physical s (physical s r) = r := by
  cases s <;> cases r <;> rfl

@[simp] theorem polarity (s : Slot m A) (r : Bool) : physical s (!r) = !(physical s r) := by
  cases s <;> cases r <;> rfl

def write (t : Test m A) (v : View (State m A)) : Pose (N t + 16) :=
  fun j => match readIdx j with
  | .inl h => v.flag h
  | .inr i => physical (slotAt t i) (value v.bits (slotAt t i))

variable [DecidableEq A]

def slotNum (t : Test m A) (s : Slot m A) : Fin (N t) :=
  ⟨(slots t).idxOf s,by rw [← slots_length t]; exact List.idxOf_lt_length_of_mem (slots_all t s)⟩

@[simp] theorem at_num (t : Test m A) (s : Slot m A) : slotAt t (slotNum t s) = s :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (slots_all t s))

@[simp] theorem num_at (t : Test m A) (i : Fin (N t)) : slotNum t (slotAt t i) = i :=
  Fin.ext ((slots_nodup t).idxOf_getElem i.val (by rw [slots_length]; exact i.isLt))

def coord (t : Test m A) (s : Slot m A) : Fin (N t + 16) := idx (.inr (slotNum t s))
def flag (t : Test m A) (h : Flag) : Fin (N t + 16) := idx (.inl h)

def view (t : Test m A) (x : Pose (N t + 16)) : View (State m A) where
  flag h := x (flag t h)
  bits := assemble fun s => physical s (x (coord t s))

@[simp] theorem read_bit (t : Test m A) (x : Pose (N t+16)) (s : Slot m A) :
    value (view t x).bits s = physical s (x (coord t s)) := by simp only [view,value_assemble]

@[simp] theorem read_z (t : Test m A) (x : Pose (N t+16)) :
    (view t x).bits.z = x (coord t .z) := rfl

@[simp] theorem read_flag (t : Test m A) (x : Pose (N t+16)) (h : Flag) :
    (view t x).flag h = x (flag t h) := rfl

@[simp] theorem write_bit (t : Test m A) (v : View (State m A)) (s : Slot m A) :
    write t v (coord t s) = physical s (value v.bits s) := by simp [write,coord]

omit [DecidableEq A] in
@[simp] theorem write_flag (t : Test m A) (v : View (State m A)) (h : Flag) :
    write t v (flag t h) = v.flag h := by simp [write,flag]

@[simp] theorem view_write (t : Test m A) (v : View (State m A)) :
    view t (write t v) = v := by
  simp only [view,write_flag,write_bit,invol,assemble_value]

theorem cover (t : Test m A) (i : Fin (N t+16)) :
    (∃ h, i = flag t h) ∨ (∃ s, i = coord t s) := by
  have z := idx_read i
  cases e : readIdx i with
  | inl h => rw [e] at z; exact .inl ⟨h,z.symm⟩
  | inr j =>
    rw [e] at z
    exact .inr ⟨slotAt t j,by rw [coord,num_at,z]⟩

@[simp] theorem write_view (t : Test m A) (x : Pose (N t+16)) :
    write t (view t x) = x := by
  funext i
  rcases cover t i with ⟨h,rfl⟩|⟨s,rfl⟩ <;> simp

end Bloom.Pattern

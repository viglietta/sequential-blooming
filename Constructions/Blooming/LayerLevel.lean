import Blooming.LayerRead

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

theorem partition {A B : Type} {t : X → Word} {c : X → Bool} (h : Bit w c)
    (a : A → X) (b : B → X)
    (l : ∀ x, c x = true → ∃ u, x = a u) (r : ∀ x, c x ≠ true → ∃ u, x = b u)
    (f : Fast (w ∘ a) (t ∘ a)) (g : Fast (w ∘ b) (t ∘ b)) : Fast w t := by
  obtain ⟨s,j,u⟩ := f
  obtain ⟨z,k,v⟩ := g
  apply Fast.change (h.branch ((Fast.self w).call j) ((Fast.self w).call k))
  intro x
  split
  next m => obtain ⟨y,rfl⟩ := l _ m; exact u y
  next m => obtain ⟨y,rfl⟩ := r _ m; exact v y

variable {n : X → Nat}

structure Head (n : X → Nat) (I : Type) where
  x : X
  use : Nat
  bound : use ≤ n x
  i : I
  p : List Port

def tape (w : X → Word) (a : Head n I) :=
  pairWords (pairWords (w a.x) (rep a.use)) (pairWords (mark a.i) (route a.p))

def zero (y : X × I × List Port) : Head n I :=
  ⟨y.1,0,Nat.zero_le _,y.2.1,y.2.2⟩
def succ (y : Mark n × I × List Port) : Head n I :=
  ⟨y.1.1,y.1.2.val+1,y.1.2.isLt,y.2.1,y.2.2⟩

theorem split_levels {t : Head n I → Word}
    (f : Fast (tape w (n:=n) ∘ zero) (t ∘ zero))
    (g : Fast (tape w (n:=n) ∘ succ) (t ∘ succ)) : Fast (tape w) t := by
  apply partition ((second (first (Fast.self (tape w (I:=I) (n:=n))))).eq (Fast.const []))
    zero succ _ _ f g
  · rintro ⟨x,k,h,i,p⟩ m
    cases k
    · exact ⟨(x,i,p),rfl⟩
    simp [rep,List.replicate_succ] at m
  · rintro ⟨x,k,h,i,p⟩ m
    cases k
    · exact False.elim (m rfl)
    next k => exact ⟨(⟨x,⟨k,h⟩⟩,i,p),rfl⟩

def inspect (f : X → Nat → I → K) (r : I → Mark n × List Port → Reply I)
    (a : Head n I) : Reply I :=
  if e : 0 < a.use then r a.i (⟨a.x,⟨a.use-1,by have := a.bound;omega⟩⟩,a.p)
  else .lit (point (f a.x 0 a.i) a.p)

theorem quick_inspect {f : X → Nat → I → K} {r : I → Mark n × List Port → Reply I}
    (base : ∀ i, Local w (fun x => f x 0 i)) (step : ∀ i, Quick (key (more w n)) (r i)) :
    Quick (tape w) (inspect f r) := by
  have a : Quick (tape w (n:=n) ∘ zero) (inspect f r ∘ zero) := by
    have u := Fast.self (tape w (I:=I) (n:=n) ∘ zero)
    have s := first (second u)
    have p := (first (first u)).pair (second (second u))
    refine ⟨Fast.const (mark (none : Option I)),Fast.const [],?_⟩
    exact casesFast s (fun i y => token (point (f y.1 0 i) y.2.2))
      (fun i => Fast.via (base i) (fun y : X × I × List Port => (y.1,y.2.2)) p)
  have b : Quick (tape w (n:=n) ∘ succ) (inspect f r ∘ succ) := by
    have u := Fast.self (tape w (I:=I) (n:=n) ∘ succ)
    have s := first (second u)
    have p := (first (first u)).pair ((second (first u)).drop (Len.const 1))
    have e : Fast (tape w (I:=I) (n:=n) ∘ succ)
        (fun y => key (more w n) (y.1,y.2.2)) := by
      apply Fast.change (p.pair (second (second u)))
      intro y
      simp [key,succ,more,rep,List.replicate_succ]
    exact Quick.switch s (fun i y => r i (y.1,y.2.2))
      (fun i => (step i).via (fun y : Mark n × I × List Port => (y.1,y.2.2)) e)
  exact ⟨split_levels a.reg b.reg,split_levels a.addr b.addr,split_levels a.out b.out⟩

def descend (a : Head n I) (r : Reply I) : Head n I :=
  match r.reg with
  | none => a
  | some i => ⟨a.x,a.use-1,(Nat.sub_le _ _).trans a.bound,i,r.addr⟩

theorem descend_time {g : Head n I → Reply I} (h : Quick (tape w) g) :
    Fast (tape w) (fun a => tape w (descend a (g a))) := by
  have u := Fast.self (tape w (n:=n) (I:=I))
  have z : Len (tape w (I:=I) (n:=n)) (fun a => a.use-1) :=
    ((second (first u)).drop (Len.const 1)).change (fun x => by simp [rep])
  let branch : Option I → Head n I → Word
    | none, a => tape w a
    | some i, a => pairWords (pairWords (w a.x) (rep (a.use-1))) (pairWords (mark i) (route (g a).addr))
  have p : ∀ i, Fast (tape w) (branch i) := by
    intro i
    cases i
    · exact u
    next i => exact ((first (first u)).pair z).pair ((Fast.const (mark i)).pair h.addr)
  apply Fast.change (casesFast h.reg branch p)
  intro x
  unfold descend
  cases (g x).reg <;> rfl

end
end Bloom.Search.RealSpace.Radical.Layer

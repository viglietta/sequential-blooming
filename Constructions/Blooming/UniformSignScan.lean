import Blooming.UniformSignLists

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

open SectionF.RegisteredListFold (encodeList foldWord foldWord_spec foldWord_polyTime)
noncomputable section
variable {X A B Q : Type} [Fintype Q] [Fintype A] [Fintype B]

def scanStep (f : Q → A → Q × B) (s : Q × List B) (a : A) :=
  ((f s.1 a).1,(f s.1 a).2::s.2)

def scan (f : Q → A → Q × B) (q : Q) (xs : List A) :=
  xs.foldl (scanStep f) (q,[])

def machine (s : Q × List B) := pairWords (mark s.1) (stripe s.2)
def line (x : (Q × List B) × A) := pairWords (machine x.1) (box x.2)

theorem step_fast (f : Q → A → Q × B) :
    Fast (line (Q:=Q) (A:=A) (B:=B)) (fun x => machine (scanStep f x.1 x.2)) := by
  have h := Fast.self (line (Q:=Q) (A:=A) (B:=B))
  have a := knowsPair (first (first h)) (first (second h))
  exact (changeTag a (fun t => (f t.1 t.2).1)).pair
    (Stream.cons (changeTag a (fun t => (f t.1 t.2).2)) (second (first h)))

def fee (Q B : Type) [Fintype Q] [Fintype B] := 2*Fintype.card Q + 4*Fintype.card B + 3

omit [Fintype A] in
theorem step_size (f : Q → A → Q × B) (s : Q × List B) (a : A) :
    (machine (scanStep f s a)).length ≤ (machine s).length + fee Q B := by
  simp only [scanStep,machine,pairWords_length,stripe_length,List.length_cons,
    Nat.mul_succ _ s.2.length,fee]
  have := mark_length (f s.1 a).1
  omega

theorem scan_time (f : Q → A → Q × B) {w : X → Word} {q : X → Q} {xs : X → List A}
    (h : Knows w q) (a : Stream w xs) :
    Knows w (fun x => (scan f (q x) (xs x)).1) ∧
    Stream w (fun x => (scan f (q x) (xs x)).2) := by
  obtain ⟨p,hp,e⟩ := step_fast f
  let g (v : Word) := (p v).take ((firstWord v).length + fee Q B)
  have poly : PolyTime g :=
    Fast.done (((Fast.self id).call hp).take
      (((Fast.self id).call firstWord_polyTime).len.add (Len.const _)))
  have len (v u : Word) : (g (pairWords v u)).length ≤ v.length + 0*u.length + fee Q B := by
    simp [g]
  have run (s : Q × List B) (i : A) :
      g (pairWords (machine s) (box i)) = machine (scanStep f s i) := by
    have t : p (pairWords (machine s) (box i)) = machine (scanStep f s i) := e (s,i)
    simp only [g,firstWord_pair,t,List.take_of_length_le (step_size f s i)]
  have applyAll (s : Q × List B) (l : List A) :
      (l.map box).foldl (fun b v => g (pairWords b v)) (machine s) =
      machine (l.foldl (scanStep f) s) := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,run,ih]
  have u := ((h.pair (Fast.const [])).pair a).call (foldWord_polyTime g poly 0 _ len)
  have b : Fast w (fun x => machine (scan f (q x) (xs x))) := by
    apply u.change
    intro x
    change foldWord g (pairWords (machine (q x,([] : List B))) (encodeList ((xs x).map box))) = _
    rw [foldWord_spec,applyAll]
    rfl
  exact ⟨first b,second b⟩

end
end Bloom.Search.RealSpace.Radical.Uniform

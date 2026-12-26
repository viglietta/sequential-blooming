import Blooming.UniformSignTrans
import ConvexUnfolding.Machines.Verifier.HullIndexing

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

open SectionF.RegisteredListFold
open SectionG.HullIndexing (lenWord_spec lenWord_polyTime)
open SectionI.Reg3 (encodeList_append)
noncomputable section

variable {X A B : Type} {w : X → Word}

def box [Fintype A] (a : A) := pairWords (mark a) (rep (2*(Fintype.card A - (mark a).length)))

def stripe [Fintype A] (xs : List A) := encodeList (xs.map box)

theorem box_length [Fintype A] (a : A) : (box a).length = 2*Fintype.card A + 1 := by
  rw [box,Complexity.pairWords_length,rep,List.length_replicate]
  have := mark_length a
  omega

theorem stripe_length [Fintype A] (xs : List A) :
    (stripe xs).length = (4*Fintype.card A+3)*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (pairWords (box a) (stripe xs)).length = _
    rw [Complexity.pairWords_length,box_length,ih,List.length_cons,Nat.mul_succ _ xs.length]
    omega

def Stream [Fintype A] (w : X → Word) (xs : X → List A) := Fast w (fun x => stripe (xs x))

theorem list_len {xs : X → List A} {e : A → Word}
    (h : Fast w (fun x => encodeList ((xs x).map e))) : Len w (fun x => (xs x).length) := by
  apply Fast.change (h.call lenWord_polyTime)
  intro x
  rw [lenWord_spec,List.length_map]
  rfl

theorem list_get {xs : X → List A} {e : A → Word} {n : X → Nat}
    (h : Fast w (fun x => encodeList ((xs x).map e))) (b : Len w n)
    (i : ∀ x, n x < (xs x).length) :
    Fast w (fun x => e ((xs x)[n x]'(i x))) := by
  apply Fast.change ((h.pair b).call nthWord_polyTime)
  intro x
  rw [nthWord_spec]
  simp [rep,List.getD_eq_getElem?_getD,i x]

theorem list_build {xs : X → List A} (e : A → Word) (h : Len w (fun x => (xs x).length))
    (u : Fast (more w (fun x => (xs x).length))
      (fun x => e ((xs x.1).get x.2))) :
    Fast w (fun x => encodeList ((xs x).map e)) := by
  have a := loop h (u.pair (Fast.const []))
  apply Fast.change a
  intro x
  have eq (l : List (Fin (xs x).length)) :
      (l.flatMap fun j => pairWords (e ((xs x).get j)) []) =
      encodeList ((l.map (xs x).get).map e) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons,ih]
      exact (encodeList_append [e ((xs x).get j)] ((l.map (xs x).get).map e)).symm
  exact (eq _).trans (by rw [← List.ofFn_eq_map,List.ofFn_get])

variable [Fintype A] [Fintype B] {xs : X → List A} {ys : X → List B}

theorem boxed {f : X → A} (h : Knows w f) : Fast w (fun x => box (f x)) :=
  casesFast h (fun t _ => box t) fun _ => Fast.const _

theorem Stream.size (h : Stream w xs) : Len w (fun x => (xs x).length) := list_len h

theorem Stream.atIdx {n : X → Nat} (h : Stream w xs) (b : Len w n)
    (i : ∀ x, n x < (xs x).length) :
    Knows w (fun x => (xs x)[n x]'(i x)) :=
  first (list_get h b i)

theorem Stream.cons {a : X → A} (h : Knows w a) (d : Stream w xs) :
    Stream w (fun x => a x :: xs x) := (boxed h).pair d

theorem Stream.zip (h : Stream w xs) (j : Stream w ys)
    (same : ∀ x, (xs x).length = (ys x).length) :
    Stream w (fun x => (xs x).zip (ys x)) := by
  let n := fun x => ((xs x).zip (ys x)).length
  have k : Len w n := h.size.change fun x => by simp [n,same x]
  refine list_build _ k (boxed ?_)
  have i := idx w n
  have u := Stream.atIdx (xs:=fun x : Mark n => xs x.1) (Fast.lift h n) i
    (fun x => by have := x.2.isLt;simpa [n,←same x.1] using this)
  have v := Stream.atIdx (xs:=fun x : Mark n => ys x.1) (Fast.lift j n) i
    (fun x => by have := x.2.isLt;simpa [n,same x.1] using this)
  apply Fast.change (knowsPair u v)
  intro x
  simp [List.getElem_zip]

end
end Bloom.Search.RealSpace.Radical.Uniform

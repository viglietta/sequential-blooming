import Blooming.SearchTask

namespace Bloom.Search.Binary.Local
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps GateInit

abbrev Scalar := { f : Word → Nat // Num f }

def eval (xs : List Scalar) (z : Word) := xs.map (fun x => x.val z)

def frames (z : Word) (xs : List Nat) : Stack z :=
  (Space.readFrames (Masks.decode (m z)) xs).take 1

theorem stack_poly (r : Bool) (xs : List Scalar) : Susp r (fun z => frames z (eval xs z)) := by
  match xs with
  | p :: d :: i :: a :: b :: _ =>
    exact Susp.one r (p.property.beq (Num.fixed 1)) d.property i.property
      a.property.mask b.property.mask
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => exact Susp.nil r

def decode (z : Word) (xs : List Nat) : State z :=
  let s := Space.readCode (Masks.decode (m z)) xs
  (s.1,s.2.take 1)

theorem decode_short (z : Word) (xs : List Nat) (h : xs.length < 5) :
    decode z xs = (.done false, []) := by
  unfold decode Space.readCode
  split <;> simp_all <;> omega

theorem parsed (r : Bool) (xs : List Scalar) : Next r (fun z => decode z (eval xs z)) := by
  have bad := (Susp.nil r).finish (Flag.const false)
  match xs with
  | p :: d :: i :: a :: b :: tail =>
    have ks := stack_poly r tail
    apply Next.congr (Next.branch (p.property.eq (Num.fixed 0))
      (Next.run r d.property a.property.mask b.property.mask ks.stored)
      (Next.branch (p.property.eq (Num.fixed 1))
        (Next.more r d.property i.property a.property.mask b.property.mask ks.stored)
        (Next.branch (p.property.eq (Num.fixed 2))
          (ks.finish (d.property.beq (Num.fixed 1))) bad)))
    intro z
    simp only [eval,List.map_cons]
    match p.val z with
    | 0 | 1 | 2 | _+3 => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] =>
    apply Next.congr bad
    intro z
    exact (decode_short _ _ (by simp [eval])).symm

theorem parse_poly (k : Nat) (f : Word → Word) (hf : PolyTime f)
    (P : Word → List Nat → Word)
    (prog : ∀ xs : List Scalar, PolyTime (fun z => P z (eval xs z))) :
    PolyTime (fun z => P z (Controller.readFields k (m z+2) (f z))) := by
  induction k generalizing f P with
  | zero => exact prog []
  | succ k ih =>
    have step := ih _ (drop_poly hf span_poly)
      (fun z ys => P z (Controller.value ((f z).take (span z).length) :: ys))
      (fun xs => prog (⟨_,Num.of_word (take_poly hf span_poly)⟩ :: xs))
    refine polyTime_congr (fun z => ?_) (cond_poly (eq_poly hf (const_poly [])) (prog []) step)
    dsimp only [List.headD_cons,eval]
    rw [Controller.readFields,span_size]
    cases f z <;> rfl

end Bloom.Search.Binary.Local

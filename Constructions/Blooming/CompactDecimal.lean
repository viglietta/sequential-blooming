import Blooming.CompactFixed
import Bridge.EmitDigits
import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryAdd

namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Bridge Complexity ConvexUnfolding
open SectionE.RegisteredPairMaps SectionF.RegisteredListFold TargetRuntime.BinaryArithmetic
open GateInit

theorem width_add (carry : Bool) (a b : Word) :
    (addCarry carry a b).length ≤ max a.length b.length + 1 := by
  induction a generalizing carry b with
  | nil =>
    induction b generalizing carry with
    | nil => cases carry <;> simp [addCarry]
    | cons b bs ih =>
      simp only [addCarry,List.length_cons,List.length_nil]
      have h := ih (carryBit carry false b)
      simp only [List.length_nil] at h
      omega
  | cons a as ih =>
    cases b with
    | nil =>
      simp only [addCarry,List.length_cons,List.length_nil]
      have h := ih (carryBit carry a false) []
      simp only [List.length_nil] at h
      omega
    | cons b bs =>
      simp only [addCarry,List.length_cons]
      have h := ih (carryBit carry a b) bs
      omega

def digitStep (v : Word) :=
  let a := firstWord v
  let d := secondWord v
  add (Controller.field d.length d.length) (add (false::a) (false::false::false::a))

theorem digit_value (a d : Word) :
    value (digitStep (pairWords a d)) = d.length + 10*value a := by
  have f : value (Controller.field d.length d.length) = d.length := by
    rw [←conv,Controller.value_field _ _ Nat.lt_two_pow_self]
  simp only [digitStep,firstWord_pair,secondWord_pair,add_value,f]
  simp [value,bit]
  omega

theorem digit_step_time : PolyTime digitStep := by
  have x := cat_poly (const_poly [false]) firstWord_polyTime
  have y := cat_poly (const_poly [false,false,false]) firstWord_polyTime
  have d := len_poly secondWord_polyTime secondWord_polyTime
  have s := addWord_polyTime.comp (pair_poly x y)
  refine polyTime_congr (fun v => ?_) (addWord_polyTime.comp (pair_poly d s))
  simp only [Function.comp_apply,addWord_pair]
  rfl

theorem digit_size (a d : Word) :
    (digitStep (pairWords a d)).length ≤ a.length + 1*d.length + 5 := by
  have h := width_add false (false::a) (false::false::false::a)
  simp only [List.length_cons] at h
  simp only [digitStep,firstWord_pair,secondWord_pair]
  apply Nat.le_trans (add_length ..)
  rw [Controller.length_field]
  unfold add
  omega

def revStep (p : Word) := pairWords (secondWord p) (firstWord p)
def rev (w : Word) := foldWord revStep (pairWords [] w)
theorem rev_time : PolyTime rev := by
  have h := foldWord_polyTime revStep (pair_poly secondWord_polyTime firstWord_polyTime)
    2 1 (fun a x => by simp only [revStep,firstWord_pair,secondWord_pair,
      SectionF.RegisteredListFold.pairWords_length];omega)
  exact h.comp (pair_poly (const_poly []) polyTime_id)

theorem rev_ok (l : List Word) : rev (encodeList l) = encodeList l.reverse := by
  rw [rev,foldWord_spec]
  have aux (w : List Word) : l.foldl (fun a x => revStep (pairWords a x)) (encodeList w)
      = encodeList (l.reverse ++ w) := by
    induction l generalizing w with
    | nil => simp
    | cons x l ih =>
      simp only [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      have e : revStep (pairWords (encodeList w) x) = encodeList (x::w) := by
        simp [revStep,encodeList]
      rw [e,ih]
  simpa [encodeList] using aux []

def binary (w : Word) := foldWord digitStep (pairWords [] (rev w))
theorem binary_time : PolyTime binary :=
  (foldWord_polyTime digitStep digit_step_time 1 5 digit_size).comp
    (pair_poly (const_poly []) rev_time)

theorem binary_value {α : Type} (l : Digits.Column.Table α) (f : Digits.Column α → Word) :
    value (binary (encodeList (l.map f))) = Digits.Column.numeral (fun c => (f c).length) l := by
  rw [binary,rev_ok,foldWord_spec]
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      digit_value,ih,Digits.Column.numeral]

end Bloom.Compact.Emit

module

public import ConvexUnfolding.Nets.Registered.Tools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered splice order (`SourceReferenceSplice.splice`) on encoded lists

Module `ConvexUnfolding.Nets.Registered.Splice`.

`splice fixed source = source.take 1 ++ (fixed.drop 1).take 561 ++ source.drop 1 ++ fixed.drop 562`
is the emission order of `fullLabels` and of the facet list of the reference constructor
(requested by REG's `constructW` design, the design notes §11 item 4).

Proved (every `PolyTime` on all input words):
* `takeW k`, `dropW k` (fixed `k`): `takeW_spec : takeW k (encodeList xs) = encodeList (xs.take k)`,
  `dropW_spec`, `takeW_polyTime`, `dropW_polyTime`;
* `spliceW_spec : spliceW (pairWords (encodeList fixed) (encodeList source)) =
  encodeList (SourceReferenceSplice.splice fixed source)` for **all** word lists, and
  `spliceW_polyTime`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList nonemptyWord nonemptyWord_spec
  nonemptyWord_polyTime)

/-- The first `k` elements of an encoded list. -/
def takeW : Nat → Word → Word
  | 0 => constWord []
  | k+1 => condWord nonemptyWord (pairWith firstWord (fun w => takeW k (secondWord w))) (constWord [])

/-- An encoded list without its first element. -/
def tailListW : Word → Word := condWord nonemptyWord secondWord (constWord [])

/-- An encoded list without its first `k` elements. -/
def dropW : Nat → Word → Word
  | 0 => fun w => w
  | k+1 => fun w => dropW k (tailListW w)

theorem takeW_polyTime : ∀k, PolyTime (takeW k)
  | 0 => constWord_polyTime []
  | k+1 => condWord_polyTime _ _ _ nonemptyWord_polyTime
      (pairWith_polyTime _ _ firstWord_polyTime
        (polyTime_comp (g:=takeW k) (takeW_polyTime k) secondWord_polyTime))
      (constWord_polyTime [])

theorem tailListW_polyTime : PolyTime tailListW :=
  condWord_polyTime _ _ _ nonemptyWord_polyTime secondWord_polyTime (constWord_polyTime [])

theorem dropW_polyTime : ∀k, PolyTime (dropW k)
  | 0 => polyTime_id
  | k+1 => polyTime_comp (g:=dropW k) (dropW_polyTime k) tailListW_polyTime

theorem pairWords_ne_nil' (a b : Word) : pairWords a b≠[] := by simp [pairWords]

theorem takeW_spec : ∀(k : Nat) (xs : List Word), takeW k (encodeList xs)=encodeList (xs.take k) := by
  intro k
  induction k with
  | zero => intro xs; rfl
  | succ k ih =>
    intro xs
    cases xs with
    | nil => simp [takeW,condWord_spec,nonemptyWord_spec,constWord,encodeList]
    | cons x xs =>
      show condWord nonemptyWord _ _ (pairWords x (encodeList xs))=pairWords x (encodeList (xs.take k))
      simp [condWord_spec,nonemptyWord_spec,pairWords_ne_nil',pairWith,ih]

theorem tailListW_spec (xs : List Word) : tailListW (encodeList xs)=encodeList (xs.drop 1) := by
  cases xs with
  | nil => simp [tailListW,condWord_spec,nonemptyWord_spec,constWord,encodeList]
  | cons x xs =>
    show condWord nonemptyWord _ _ (pairWords x (encodeList xs))=encodeList xs
    simp [condWord_spec,nonemptyWord_spec,pairWords_ne_nil']

theorem dropW_spec : ∀(k : Nat) (xs : List Word), dropW k (encodeList xs)=encodeList (xs.drop k) := by
  intro k
  induction k with
  | zero => intro xs; rfl
  | succ k ih =>
    intro xs
    show dropW k (tailListW (encodeList xs))=_
    rw [tailListW_spec,ih,List.drop_drop]
    congr 2
    omega

/-- **Registered splice**: input `pairWords fixedList sourceList`. -/
def spliceW : Word → Word :=
  catF (fun w => takeW 1 (secondWord w))
    (catF (fun w => takeW 561 (tailListW (firstWord w)))
      (catF (fun w => tailListW (secondWord w)) (fun w => dropW 562 (firstWord w))))

theorem spliceW_polyTime : PolyTime spliceW :=
  catF_polyTime _ _ (polyTime_comp (g:=takeW 1) (takeW_polyTime 1) secondWord_polyTime)
    (catF_polyTime _ _ (polyTime_comp (g:=takeW 561) (takeW_polyTime 561)
        (polyTime_comp (g:=tailListW) tailListW_polyTime firstWord_polyTime))
      (catF_polyTime _ _ (polyTime_comp (g:=tailListW) tailListW_polyTime secondWord_polyTime)
        (polyTime_comp (g:=dropW 562) (dropW_polyTime 562) firstWord_polyTime)))

theorem spliceW_spec (fixed source : List Word) :
    spliceW (pairWords (encodeList fixed) (encodeList source))=
      encodeList (SectionD.SourceReferenceSplice.splice fixed source) := by
  simp only [spliceW,catF_spec,firstWord_pair,secondWord_pair,takeW_spec,tailListW_spec,dropW_spec,
    SectionD.SourceReferenceSplice.splice,encodeList_append,List.append_assoc]

end ConvexUnfolding.SectionI.Reg3

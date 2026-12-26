module

public import ConvexUnfolding.Nets.Registered.ConstructFun
public import ConvexUnfolding.Nets.Registered.CoreAssembly
public import ConvexUnfolding.Nets.Registered.Gradients
public import ConvexUnfolding.Nets.Registered.Splice

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered tools for `constructW`

Module `ConvexUnfolding.Nets.Registered.RegTools`.

All `PolyTime` statements are unconditional (every input word).
* `flatW` (concatenation of an encoded list of words) with `flatW_encodeLists`;
* `rangeW`: `rangeW (1^k) = encodeList [1^0, …, 1^(k-1)]` (`rangeW_spec`, `rangeW_polyTime`);
* `relWord`, `shiftInstrW`: a constant relative instruction word and its registered shift by a
  unary base (`shiftInstrW_rep : InstrRep (shiftInstrW (pairWords 1^base (relWord i))) (shiftI base i)`);
* `sqnW`: `Represents (sqnW gw) (g.1²+g.2²)` for a gradient word;
* `uPointW`: point word of `shiftT base rs a b c` from a unary base (`uPointW_rep`);
* closed forms `srcProg_closed`, `srcRegs_closed` of the recursive source program and registers;
* `histWs`, `histWs_rep`, `range_flatMap_zip` for the history emission.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList nthWord nthWord_spec nthWord_polyTime
  nonemptyWord nonemptyWord_spec nonemptyWord_polyTime)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionF.SignedRationalField (ratAdd ratMul ratAdd_polyTime ratMul_polyTime)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction)
open ConvexUnfolding.SectionC.SourceFanGeometry (Gradient)

/-! ## Flattening -/

def flatW : W → W := catMapW (fun w => w)

theorem flatW_polyTime : PolyTime flatW := catMapW_polyTime _ polyTime_id 1 0 (fun x => by simp)

theorem flatW_encodeLists (ys : List (List W)) : flatW (encodeList (ys.map encodeList))=encodeList ys.flatten := by
  rw [flatW,catMapW_spec]
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,List.flatMap_cons,List.flatten_cons,ih,Reg3.encodeList_append]

/-! ## Unary index lists -/

def rstep : W → W :=
  pairWith (Reg3.catF firstWord (constWord [true])) (Reg3.catF secondWord (pairWith firstWord (constWord [])))

theorem rstep_spec (c acc : W) : rstep (pairWords c acc)=pairWords (c++[true]) (acc++pairWords c []) := by
  simp [rstep,pairWith,Reg3.catF_spec,constWord]

def rep (j : Nat) : W := List.replicate j true

theorem iter_rstep : ∀ (k m : Nat) (L : List W),
    iter rstep k (pairWords (rep m) (encodeList L))=
      pairWords (rep (m+k)) (encodeList (L++(List.range' m k).map rep)) := by
  intro k
  induction k with
  | zero => intro m L; simp
  | succ k ih =>
    intro m L
    rw [iter_succ,rstep_spec,show rep m++[true]=rep (m+1) by simp [rep,List.replicate_succ'],
      show encodeList L++pairWords (rep m) []=encodeList (L++[rep m]) by rw [Reg3.encodeList_append]; rfl,ih]
    simp [List.range'_succ,Nat.add_assoc,Nat.add_comm 1 k]

def rangeW (w : W) : W := secondWord (iterateWith rstep (constWord (pairWords [] [])) (fun w => w) w)

theorem rangeW_spec (k : Nat) : rangeW (rep k)=encodeList ((List.range k).map rep) := by
  have h := iter_rstep k 0 []
  simp only [rangeW,iterateWith,constWord]
  rw [show (rep k).length=k by simp [rep]]
  have e : pairWords [] []=pairWords (rep 0) (encodeList []) := rfl
  rw [e,h]; simp [List.range_eq_range']

theorem rstep_polyTime : PolyTime rstep :=
  pairWith_polyTime _ _ (Reg3.catF_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
    (Reg3.catF_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)))

theorem rangeW_polyTime : PolyTime rangeW := by
  have hi : PolyTime (iterateWord rstep) := by
    apply Reg3.iterateWord_polyTime_of_counter rstep rstep_polyTime 2 1
    · intro a; simp [rstep,pairWith]
    · intro a; simp [rstep,pairWith,Reg3.catF_spec,constWord]
    · intro a; simp [rstep,pairWith,Reg3.catF_spec,constWord,Reg3.pairWords_len]; omega
  exact PolyTime.comp secondWord_polyTime
    (iterateWith_polyTime _ _ _ hi (constWord_polyTime _) polyTime_id)

/-! ## Relative instruction words and their registered shift -/

def relWord : Instruction → W
  | .constant q => pairWords [false,false] (pairWords (natBits 0) (ratWord q))
  | .parameter => pairWords [false,false] (pairWords (natBits 1) [])
  | .negate a => pairWords [true,false] (pairWords (natBits 2) (rep a))
  | .inverse a => pairWords [true,false] (pairWords (natBits 5) (rep a))
  | .add a b => pairWords [true,true] (pairWords (natBits 3) (pairWords (rep a) (rep b)))
  | .multiply a b => pairWords [true,true] (pairWords (natBits 4) (pairWords (rep a) (rep b)))

/-- Input `pairWords baseU rw`: the relative instruction `rw` shifted by `|baseU|`. -/
def shiftInstrW : W → W :=
  let base := firstWord
  let flag := firstWord ∘ secondWord
  let tag := firstWord ∘ secondWord ∘ secondWord
  let pay := secondWord ∘ secondWord ∘ secondWord
  condWord (SectionE.RegisteredWordViews.headWord ∘ flag)
    (condWord (SectionE.RegisteredWordViews.headWord ∘ SectionE.RegisteredWordViews.tailWord ∘ flag)
      (pairWith tag (pairWith (lenW ∘ Reg3.catF base (firstWord ∘ pay)) (lenW ∘ Reg3.catF base (secondWord ∘ pay))))
      (pairWith tag (lenW ∘ Reg3.catF base pay)))
    (pairWith tag pay)

theorem shiftInstrW_polyTime : PolyTime shiftInstrW := by
  have hf : PolyTime (firstWord ∘ secondWord) := PolyTime.comp firstWord_polyTime secondWord_polyTime
  have ht : PolyTime (firstWord ∘ secondWord ∘ secondWord) :=
    PolyTime.comp firstWord_polyTime (PolyTime.comp secondWord_polyTime secondWord_polyTime)
  have hp : PolyTime (secondWord ∘ secondWord ∘ secondWord) :=
    PolyTime.comp secondWord_polyTime (PolyTime.comp secondWord_polyTime secondWord_polyTime)
  have hl := fun (g : W → W) (hg : PolyTime g) =>
    PolyTime.comp lenW_polyTime (Reg3.catF_polyTime firstWord g firstWord_polyTime hg)
  exact condWord_polyTime _ _ _ (PolyTime.comp SectionE.RegisteredWordViews.headWord_polyTime hf)
    (condWord_polyTime _ _ _
      (PolyTime.comp SectionE.RegisteredWordViews.headWord_polyTime (PolyTime.comp SectionE.RegisteredWordViews.tailWord_polyTime hf))
      (pairWith_polyTime _ _ ht (pairWith_polyTime _ _ (hl _ (PolyTime.comp firstWord_polyTime hp))
        (hl _ (PolyTime.comp secondWord_polyTime hp))))
      (pairWith_polyTime _ _ ht (hl _ hp)))
    (pairWith_polyTime _ _ ht hp)

theorem lenW_rep (base a : Nat) : value (lenW (rep base++rep a))=base+a := by
  rw [lenW_value]; simp [rep]

theorem shiftInstrW_rep (base : Nat) (i : Instruction) :
    InstrRep (shiftInstrW (pairWords (rep base) (relWord i))) (shiftI base i) := by
  cases i with
  | constant q =>
    refine ⟨ratWord q,?_,ratWord_represents q⟩
    simp [shiftInstrW,relWord,condWord_spec,pairWith,SectionE.RegisteredWordViews.headWord_spec]
  | parameter =>
    show InstrRep _ Instruction.parameter
    simp [shiftInstrW,relWord,condWord_spec,pairWith,SectionE.RegisteredWordViews.headWord_spec]
    rfl
  | negate a =>
    refine ⟨lenW (rep base++rep a),?_,lenW_rep base a⟩
    simp [shiftInstrW,relWord,condWord_spec,pairWith,SectionE.RegisteredWordViews.headWord_spec,
      SectionE.RegisteredWordViews.tailWord,Reg3.catF_spec]
  | inverse a =>
    refine ⟨lenW (rep base++rep a),?_,lenW_rep base a⟩
    simp [shiftInstrW,relWord,condWord_spec,pairWith,SectionE.RegisteredWordViews.headWord_spec,
      SectionE.RegisteredWordViews.tailWord,Reg3.catF_spec]
  | add a b =>
    refine ⟨lenW (rep base++rep a),lenW (rep base++rep b),?_,lenW_rep base a,lenW_rep base b⟩
    simp [shiftInstrW,relWord,condWord_spec,pairWith,SectionE.RegisteredWordViews.headWord_spec,
      SectionE.RegisteredWordViews.tailWord,Reg3.catF_spec]
  | multiply a b =>
    refine ⟨lenW (rep base++rep a),lenW (rep base++rep b),?_,lenW_rep base a,lenW_rep base b⟩
    simp [shiftInstrW,relWord,condWord_spec,pairWith,SectionE.RegisteredWordViews.headWord_spec,
      SectionE.RegisteredWordViews.tailWord,Reg3.catF_spec]

/-! ## Gradient constants -/

def cw (r : W) : W := pairWords (natBits 0) r

theorem cw_rep {r : W} {q : Rat} (h : Represents r q) : InstrRep (cw r) (.constant q) := ⟨r,rfl,h⟩

def sqnW : W → W :=
  fun w => ratAdd (pairWords (ratMul (pairWords (firstWord w) (firstWord w)))
    (ratMul (pairWords (secondWord w) (secondWord w))))

theorem sqnW_polyTime : PolyTime sqnW := by
  have h1 : PolyTime (fun w => ratMul (pairWith firstWord firstWord w)) :=
    PolyTime.comp ratMul_polyTime (pairWith_polyTime _ _ firstWord_polyTime firstWord_polyTime)
  have h2 : PolyTime (fun w => ratMul (pairWith secondWord secondWord w)) :=
    PolyTime.comp ratMul_polyTime (pairWith_polyTime _ _ secondWord_polyTime secondWord_polyTime)
  exact PolyTime.comp ratAdd_polyTime (pairWith_polyTime _ _ h1 h2)

theorem sqnW_rep {w : W} {g : Gradient} (h : Reg3.GradRep w g) : Represents (sqnW w) (sqn g) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h
  simp only [sqnW,firstWord_pair,secondWord_pair,sqn]
  exact SectionF.SupportingPlaneProgram.Represents.add (SectionF.SupportingPlaneProgram.Represents.mul ha ha)
    (SectionF.SupportingPlaneProgram.Represents.mul hb hb)

theorem gradRep_fst {w : W} {g : Gradient} (h : Reg3.GradRep w g) : Represents (firstWord w) g.1 := by
  obtain ⟨a,b,rfl,ha,_⟩ := h; simpa using ha

theorem gradRep_snd {w : W} {g : Gradient} (h : Reg3.GradRep w g) : Represents (secondWord w) g.2 := by
  obtain ⟨a,b,rfl,_,hb⟩ := h; simpa using hb

/-! ## Point words at a unary base -/

/-- Point word of `shiftT |baseU| rs a b c`, from the unary base. -/
def uPointW (rs : List Nat) (a b c : Nat) : W → W :=
  pairWith (lenW ∘ Reg3.catF (fun w => w) (constWord (rep (rs.getD a 0))))
    (pairWith (lenW ∘ Reg3.catF (fun w => w) (constWord (rep (rs.getD b 0))))
      (lenW ∘ Reg3.catF (fun w => w) (constWord (rep (rs.getD c 0)))))

theorem uPointW_polyTime (rs : List Nat) (a b c : Nat) : PolyTime (uPointW rs a b c) := by
  have h := fun k => PolyTime.comp lenW_polyTime (Reg3.catF_polyTime (fun w => w) (constWord (rep k)) polyTime_id
    (constWord_polyTime _))
  exact pairWith_polyTime _ _ (h _) (pairWith_polyTime _ _ (h _) (h _))

theorem uPointW_rep (rs : List Nat) (a b c base : Nat) : PWRep (uPointW rs a b c (rep base)) (shiftT base rs a b c) :=
  ⟨_,_,_,rfl,by simp [Reg3.catF_spec,constWord,lenW_rep,shiftT],by simp [Reg3.catF_spec,constWord,lenW_rep,shiftT],
    by simp [Reg3.catF_spec,constWord,lenW_rep,shiftT]⟩

theorem pwRep_pointWordOf (r : R3) : PWRep (pointWordOf r) r :=
  ⟨_,_,_,rfl,natBits_value _,natBits_value _,natBits_value _⟩

/-! ## Closed forms -/

def gd (gs : List Gradient) (j : Nat) : Gradient := gs.getD j (0,0)

theorem srcProg_closed : ∀ (gs : List Gradient) (base : Nat) (g : Gradient),
    srcProg base g gs=(List.range gs.length).flatMap (fun j => regBlock (base+Lb*j) (gd (g::gs) j) (gd (g::gs) (j+1)))++
      finBlock (base+Lb*gs.length) (gd (g::gs) gs.length) := by
  intro gs
  induction gs with
  | nil => intro base g; simp [srcProg,gd]
  | cons h hs ih =>
    intro base g
    rw [srcProg,ih,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have e : ∀ j, base+Lb*(j+1)=base+Lb+Lb*j := by intro j; rw [Nat.mul_succ]; omega
    simp only [e,Nat.mul_zero,Nat.add_zero,List.append_assoc]
    rfl

/-- Previous point register of block `j`. -/
def prevR (base : Nat) (p0 : R3) (j : Nat) : R3 := if j=0 then p0 else shiftT (base+Lb*(j-1)) regRes 4 5 6

def facetPair (base : Nat) (r0 r1 p0 : R3) (j : Nat) : List (R3 × R3 × R3 × R3) :=
  [(prevR base p0 j,r0,shiftT (base+Lb*j) regRes 4 5 6,shiftT (base+Lb*j) regRes 0 1 2),
   (r1,prevR base p0 j,shiftT (base+Lb*j) regRes 4 5 6,shiftT (base+Lb*j) regRes 3 1 2)]

theorem srcRegs_closed (r0 r1 : R3) : ∀ (k base : Nat) (p0 : R3),
    srcRegs base r0 r1 p0 k=(List.range k).flatMap (facetPair base r0 r1 p0)++
      [(r0,r1,prevR base p0 k,shiftT (base+Lb*k) finRes 0 1 2)] := by
  intro k
  induction k with
  | zero => intro base p0; simp [srcRegs,prevR]
  | succ k ih =>
    intro base p0
    rw [srcRegs,ih,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have e : ∀ j, base+Lb*(j+1)=base+Lb+Lb*j := by intro j; rw [Nat.mul_succ]; omega
    have hp : ∀ j, prevR (base+Lb) (shiftT base regRes 4 5 6) j=prevR base p0 (j+1) := by
      intro j
      cases j with
      | zero => simp [prevR]
      | succ j => simp only [prevR]; simp; rw [e j]
    have hfp : facetPair (base+Lb) r0 r1 (shiftT base regRes 4 5 6)=fun j => facetPair base r0 r1 p0 (j+1) := by
      funext j; simp only [facetPair,hp,e]
    rw [hfp,hp k,← e k]
    simp [facetPair,prevR]

/-! ## History emission -/

def histWs (rws : List W) (bs : List (List Instruction)) : List W :=
  (rws.zip bs).flatMap fun p => cw p.1::p.2.map instrWord

theorem histWs_rep : ∀ {rws : List W} {rs : List Rat} (bs : List (List Instruction)), ListRel Represents rws rs →
    ListRel InstrRep (histWs rws bs) (emitR rs bs)
  | _,_,_,.nil => by simpa [histWs,emitR] using (ListRel.nil : ListRel InstrRep [] [])
  | _,_,[],.cons _ _ => by simpa [histWs,emitR] using (ListRel.nil : ListRel InstrRep [] [])
  | _,_,b::bs,.cons h t => by
    simp only [histWs,emitR,List.zip_cons_cons,List.flatMap_cons]
    refine ListRel.cons (cw_rep h) (lr_append' ?_ (histWs_rep bs t))
    clear t h
    induction b with
    | nil => exact ListRel.nil
    | cons i is ih => exact ListRel.cons (instrWord_rep i) ih

theorem range_flatMap_zip {α β γ : Type} (F : α → β → List γ) (da : α) (db : β) :
    ∀ (as : List α) (bs : List β), as.length=bs.length →
      (List.range bs.length).flatMap (fun k => F (as.getD k da) (bs.getD k db))=(as.zip bs).flatMap (fun p => F p.1 p.2) := by
  intro as
  induction as with
  | nil => intro bs h; cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at h
      rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.zip_cons_cons,
        List.flatMap_cons]
      simp only [List.getD_cons_zero,List.getD_cons_succ]
      rw [ih bs h]

end ConvexUnfolding.SectionI.Reg

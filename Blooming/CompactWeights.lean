import Blooming.CompactRows

namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Bridge Complexity ConvexUnfolding GateInit
open SectionE.RegisteredPairMaps SectionF.RegisteredListFold TargetRuntime.BinaryArithmetic
open SectionI.Reg (rep mapWith mapWith_spec mapWith_polyTime)
open Digits (Column)
variable {m n : Nat}

def countWord (v : Word) :=
  Bridge.Emit.tally Bridge.Emit.matchLit (pairWords (firstWord v) (secondWord (secondWord v)))

theorem count_time : PolyTime countWord := by
  refine polyTime_congr (fun v => ?_) ((Bridge.Emit.tally_poly Bridge.Emit.matchLit_poly).comp
    (pair_poly firstWord_polyTime (secondWord_polyTime.comp secondWord_polyTime)))
  simp only [Function.comp_def,countWord]

def countDigit (i : Site m n) (c : Column (Site m n)) :=
  countWord (pairWords (name i) (printCol c))

section
variable [DecidableEq (Site m n)]

theorem count_exact (i : Site m n) (c : Column (Site m n)) :
    (countDigit i c).length = @List.count _ (instBEqOfDecidableEq : BEq (Site m n)) i c.labels := by
  rw [countDigit,countWord,firstWord_pair,secondWord_pair,printCol,secondWord_pair,
    order,Bridge.Emit.tally_spec,List.flatMap_map]
  generalize c.labels = s
  let _ : BEq (Site m n) := instBEqOfDecidableEq
  induction s with
  | nil => rfl
  | cons j s ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.count_cons]
    by_cases e : j = i
    · subst j
      simp [Bridge.Emit.matchLit,Nat.add_comm]
    · simp [Bridge.Emit.matchLit,unique_name.eq_iff,e]

def weightOut (v : Word) := binary (mapWith countWord (pairWords (secondWord v) (firstWord v)))
theorem weight_time : PolyTime weightOut := by
  refine polyTime_congr (fun v => ?_) (binary_time.comp ((mapWith_polyTime _ count_time).comp
    (pair_poly secondWord_polyTime firstWord_polyTime)))
  simp only [Function.comp_def,weightOut]

theorem weight_correct (cs : Column.Table (Site m n)) (i : Site m n) :
    value (weightOut (pairWords (rows cs) (name i))) = Column.coeff cs i := by
  rw [weightOut,firstWord_pair,secondWord_pair,rows,mapWith_spec,List.map_map]
  simp only [Function.comp_def]
  rw [show (fun c => countWord (pairWords (name i) (printCol c))) = countDigit i from rfl]
  rw [binary_value]
  unfold Column.coeff
  apply congrArg (fun g => Column.numeral g cs)
  exact funext (count_exact i)
end

def targetOut (v : Word) :=
  binary (mapWith (firstWord ∘ secondWord) (pairWords [] v))

theorem target_time : PolyTime targetOut := by
  refine polyTime_congr (fun v => ?_) (binary_time.comp
    ((mapWith_polyTime _ (firstWord_polyTime.comp secondWord_polyTime)).comp
    (pair_poly (const_poly []) polyTime_id)))
  simp only [Function.comp_def,targetOut]

theorem target_correct (cs : Column.Table (Site m n)) :
    value (targetOut (rows cs)) = Column.numeral Column.digit cs := by
  rw [targetOut,rows,mapWith_spec,List.map_map]
  simp only [Function.comp_def,secondWord_pair,printCol,firstWord_pair]
  rw [binary_value]
  simp [rep]

def weigh (x : Fixed) (i : Site x.m x.G.length) :=
  weightOut (pairWords (rows (table x.G x.a x.b)) (name i))

def weights (x : Fixed) := (all x.m x.G.length).map (weigh x)

theorem weight_spec (x : Fixed) (i : Site x.m x.G.length) :
    value (weigh x i) = (register x).weight i := weight_correct _ i

theorem all_weights : Fast encode (fun x => encodeList (weights x)) := by
  apply Fast.change ((print_time.pair sites).call (mapWith_polyTime _ weight_time))
  intro x
  rw [order,mapWith_spec,List.map_map]
  simp only [Function.comp_def,weights]
  apply congrArg encodeList
  apply List.map_congr_left
  intro i _
  rw [weigh]

end Bloom.Compact.Emit

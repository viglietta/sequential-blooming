import Blooming.EmitPlaneField

namespace Bloom.Plan.EmitPlane
open Search.Binary.Gen
open Complexity ConvexUnfolding Bridge GateInit
open SectionE.RegisteredPairMaps SectionF.RegisteredListFold TargetRuntime.BinaryArithmetic
open Compact Compact.Emit
noncomputable section

def sumWords (v : Word) := foldWord addWord (pairWords [] v)

theorem growth (a b : Word) :
    (addWord (pairWords a b)).length ≤ a.length + 1*b.length + 1 := by
  rw [addWord_pair,add]
  have u := width_add false a b
  omega

theorem sum_time : PolyTime sumWords :=
  (foldWord_polyTime _ addWord_polyTime 1 1 growth).comp (pair_poly (const_poly []) polyTime_id)

theorem sum_value (l : List Word) : value (sumWords (encodeList l)) = (l.map value).sum := by
  have run (xs : List Word) (a : Word) :
      value (xs.foldl (fun s x => addWord (pairWords s x)) a) = value a + (xs.map value).sum := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,addWord_pair,add_value,List.map_cons,List.sum_cons,Nat.add_assoc]
  rw [sumWords,foldWord_spec,run]
  simp [value]

theorem sum_weights (d : Fixed) : ((weights d).map value).sum = Logic.K (register d) := by
  simp only [weights,List.map_map,Function.comp_def,weight_spec,all,List.map_append,
    List.sum_append,Logic.K,Logic.ell,Logic.sumBits,ite_true,Nat.add_assoc]
  rfl

theorem total_time : Q encode (fun d => (Logic.K (register d) : ℚ)) := by
  apply Fast.change (from_binary (all_weights.call sum_time))
  intro x
  dsimp only
  rw [sum_value,sum_weights]

theorem data_time : Len encode (fun d => Logic.N (register d)) := by
  apply Fast.change (((width.times 10).add (raw_graph.number.times 4)).add (Len.const 16))
  intro x
  dsimp only
  rw [register,data_count]

theorem fee_time :
    Q encode (fun d => (Spare.weight (register d) (spare d.m d.G.length) : ℚ)) := by
  have q : Fast encode (fun d => weigh d (Compact.F d.m d.G.length)) :=
    (print_time.pair (Fast.const [true,true,true,true,true])).call weight_time
  apply Fast.change (from_binary q)
  intro x
  dsimp only
  rw [weight_spec]
  rfl

end
end Bloom.Plan.EmitPlane

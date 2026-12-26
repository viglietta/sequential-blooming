import Blooming.BitMachineAccess
import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryAdd

namespace Bridge.GateAdvance
open Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open TargetRuntime.BinaryArithmetic GateInit
variable {x y : Word → Nat} {g : Word → Word}

theorem Num.record (n : Num x) (p : PolyTime g) :
    PolyTime (fun z => Controller.field (g z).length (x z)) := by
  obtain ⟨f,t,b⟩ := n
  exact polyTime_congr (fun w => by rw [b]) (field_poly p t)

theorem Num.plus (a : Num x) (b : Num y) : Num (fun z => x z + y z) := by
  obtain ⟨f,t,h⟩ := a
  obtain ⟨g,u,k⟩ := b
  refine ⟨_,polyTime_comp (g:=addWord) addWord_polyTime (pair_poly t u),fun z => ?_⟩
  rw [addWord_pair_value,h,k]

theorem Num.increment (a : Num x) : Num (fun z => x z + 1) := a.plus (Num.fixed 1)

theorem Num.minus (a : Num x) (b : Num y) : Num (fun z => x z - y z) := by
  obtain ⟨f,t,h⟩ := a
  obtain ⟨g,u,k⟩ := b
  refine ⟨_,polyTime_comp (g:=subtractWord) subtractWord_polyTime (pair_poly t u),fun z => ?_⟩
  rw [subtractWord,PairArithmetic.wordFunction_pair,subtract_value,h,k]

theorem Num.half (a : Num x) : Num (fun z => x z / 2) := by
  obtain ⟨f,t,h⟩ := a
  refine ⟨_,drop_poly t (const_poly [false]),fun z => ?_⟩
  dsimp only
  rw [← h]
  cases f z with
  | nil => rfl
  | cons b l =>
    change value l = value (b::l)/2
    cases b <;> simp [value,bit]
    omega

theorem Num.odd (a : Num x) : Flag (fun z => decide (x z % 2 = 1)) := by
  obtain ⟨f,t,h⟩ := a
  refine polyTime_congr (fun z => ?_) (field_poly (const_poly [false]) t)
  rw [h]
  change [(x z % 2 == 1)] = [decide (x z % 2 = 1)]
  congr 1

theorem Num.lessEq (a : Num x) (b : Num y) : Flag (fun z => decide (x z ≤ y z)) := by
  exact polyTime_congr (fun z => by simp [Nat.sub_eq_zero_iff_le])
    ((a.minus b).eq (Num.fixed 0))

theorem Num.less (a : Num x) (b : Num y) : Flag (fun z => decide (x z < y z)) :=
  a.increment.lessEq b

theorem Num.exponential (p : PolyTime g) : Num (fun z => 2^(g z).length) := by
  refine ⟨_,cat_poly (repeat_poly false p) (const_poly [true]),fun z => ?_⟩
  rw [value_append,← field_zero,← conv,Controller.value_field _ _ (by positivity)]
  simp [Controller.length_field,value,bit]

end Bridge.GateAdvance

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

variable {α : Type} {f : Word → α → Word} {x y : Word → α}

theorem branch {c : Word → Bool} (p : Flag c)
    (a : PolyTime (fun z => f z (x z))) (b : PolyTime (fun z => f z (y z))) :
    PolyTime (fun z => f z (if c z then x z else y z)) := by
  refine polyTime_congr (fun z => ?_) (cond_poly p a b)
  simp only [List.headD_cons]
  cases c z <;> rfl

theorem branchP {c : Word → Prop} [DecidablePred c] (p : Flag (fun z => decide (c z)))
    (a : PolyTime (fun z => f z (x z))) (b : PolyTime (fun z => f z (y z))) :
    PolyTime (fun z => f z (if c z then x z else y z)) := by
  refine polyTime_congr (fun z => ?_) (cond_poly p a b)
  simp only [List.headD_cons,decide_eq_true_eq]
  split <;> rfl

end Bloom.Search.RealSpace.Radical.Bits.Machine

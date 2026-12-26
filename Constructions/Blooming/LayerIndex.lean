import Blooming.LayerPath
import Blooming.BitMachineRows

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

open Binary.Turn
variable {m n : X → Nat}

theorem leBit (a : Len w m) (b : Len w n) : Bit w (fun x => decide (m x ≤ n x)) := by
  apply Fast.change (Fast.eq (Job.minus a b) (Len.const 0))
  intro x
  simp [rep,Nat.sub_eq_zero_iff_le]

theorem ltBit (a : Len w m) (b : Len w n) : Bit w (fun x => decide (m x < n x)) :=
  leBit (a.add (Len.const 1)) b

theorem repRange {m n : Nat} (h : m ≤ n) :
    ((List.finRange n).flatMap fun i => if i.val < m then [true] else []) = rep m := by
  induction n generalizing m with
  | zero => simp [show m = 0 by omega,rep]
  | succ n ih =>
    cases m with
    | zero => simp [rep]
    | succ m =>
      rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
      simp only [Fin.val_zero,Fin.val_succ,Nat.zero_lt_succ,ite_true,
        Nat.succ_lt_succ_iff,List.singleton_append,ih (by omega : m ≤ n)]
      exact (List.replicate_succ ..).symm

theorem quotient (a : Len w m) (b : Len w n) : Len w (fun x => m x / n x) := by
  have c := (idx w m).add (Len.const 1)
  have p := leBit (c.mul (b.lift m)) (a.lift m)
  have t := ltBit (Len.const 0) b
  have div := loop a (p.branch (Fast.const [true]) (Fast.const []))
  apply Fast.change (t.branch div (Fast.const []))
  intro x
  simp only [decide_eq_true_eq]
  split
  next h =>
    have d := repRange (Nat.div_le_self (m x) (n x))
    simpa only [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le h] using d
  next h => simp [show n x = 0 by omega,rep]

theorem remainder (a : Len w m) (b : Len w n) : Len w (fun x => m x % n x) := by
  apply Fast.change (Job.minus a (b.mul (quotient a b)))
  intro x
  simp only [Nat.mod_eq_sub_mul_div]

theorem chooseBit {t u v : X → Bool} (h : Bit w t) (a : Bit w u) (b : Bit w v) :
    Bit w (fun x => if t x then u x else v x) :=
  (h.branch a b).change (fun _ => by dsimp only; split <;> rfl)

theorem chooseLen {t : X → Bool} (h : Bit w t) (a : Len w m) (b : Len w n) :
    Len w (fun x => if t x then m x else n x) :=
  (h.branch a b).change (fun _ => by dsimp only; split <;> rfl)

theorem chooseAff {t : X → Bool} {a b : X → Form} (h : Bit w t)
    (u : Aff w blank a) (v : Aff w blank b) :
    Aff w blank (fun x => if t x then a x else b x) := by
  constructor
  · simpa only [apply_ite] using Poly.select h u.a₁ v.a₁
  · simpa only [apply_ite] using Poly.select h u.a₂ v.a₂
  · simpa only [apply_ite] using Poly.select h u.a₃ v.a₃
  · simpa only [apply_ite] using Poly.select h u.a₄ v.a₄
end
end Bloom.Search.RealSpace.Radical.Layer

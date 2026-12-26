import Blooming.BitMachineTrace
import Bridge.EmitRows

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)
open SectionF.RegisteredListFold (encodeList)

def many (f g : Word → Word) :=
  Emit.concat firstWord f (fun w => List.replicate (g w).length false)

theorem many_fast {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (many f g) := Emit.concat_poly firstWord_polyTime hf (repeat_poly false hg)

theorem repeated (n : Nat) :
    List.replicate n false = encodeList (List.replicate n []) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.replicate_succ,encodeList,ih];rfl

theorem many_length (f g : Word → Word) (w : Word) :
    (many f g w).length = (f w).length * (g w).length := by
  rw [many,Emit.concat_spec _ _ _ _ _ (repeated (g w).length)]
  generalize (g w).length = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,List.length_append,ih,firstWord_pair,Nat.mul_succ,
      Nat.add_comm]

def clock : Nat → Nat → Word → Word
  | c,0 => fun _ => List.replicate c false
  | c,k+1 => many (clock c k) (fun w => false::w)

theorem clock_fast (c k : Nat) : PolyTime (clock c k) := by
  induction k with
  | zero => exact const_poly _
  | succ k ih => exact many_fast ih (cat_poly (const_poly [false]) polyTime_id)

theorem clock_length (c k : Nat) (w : Word) :
    (clock c k w).length = powerBound c k w.length := by
  induction k with
  | zero => simp [clock,powerBound_eq]
  | succ k ih =>
    rw [clock,many_length,ih,List.length_cons,powerBound_eq,powerBound_eq,pow_succ,Nat.mul_assoc]

def bound (p : Nat → Nat) (n : Nat) := bill n (p n) (p n)

theorem bound_poly {p : Nat → Nat} (h : PolynomialBound p) : PolynomialBound (bound p) :=
  ((((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    ((PolynomialBound.constant 14).mul h)).add (PolynomialBound.constant 56)).add
    (h.mul (((PolynomialBound.constant 42).mul h).add (PolynomialBound.constant 163)))

theorem bill_le {n k d m : Nat} (a : k ≤ m) (b : d ≤ m) : bill n k d ≤ bill n m m :=
  Nat.add_le_add (by omega : 2*n + 14*k + 56 ≤ 2*n + 14*m + 56)
    (Nat.mul_le_mul b (by omega))

end Bloom.Search.RealSpace.Radical.Bits.Machine

import Blooming.UniformSignScalar
import Blooming.SearchRat

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route label)

variable {X : Type} {w u b : X → Word} {q : X → ℚ} {v : X → Nat}

theorem bitTag {p : X → Bool} (h : Bit w p) : Knows w p :=
  dispatch (e:=fun t => [t]) (fun _ _ h => (List.cons.inj h).1) h
    (fun t _ => mark t) (fun _ => Fast.const _)

theorem bit_of_field (v i : Nat) :
    ((Controller.field (v.log2+1) v).drop (min i (v.log2+1))).headD false = v.testBit i := by
  by_cases h : i < v.log2+1
  · simp [← Binary.field_eq,List.headD_eq_head?_getD,List.head?_drop,min_eq_left h.le,h]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt h))),min_eq_right (le_of_not_gt h)]
    rw [← Controller.length_field (v.log2+1) v]
    simp [Controller.length_field,List.headD_eq_head?_getD,List.head?_drop]

theorem nat_split (h : Fast w (fun x => Binary.natural (v x) ++ u x)) :
    Fast w (fun x => Controller.field ((v x).log2+1) (v x)) ∧ Fast w u := by
  have k : Len w (fun x => (v x).log2+1) :=
    (h.tally.add (Len.const 1)).change fun _ => by dsimp only; rw [Binary.natural,List.append_assoc,
      Binary.count_unary]
  have r : Fast w (fun x => Controller.field ((v x).log2+1) (v x) ++ u x) := by
    apply (h.drop k).change
    intro x
    rw [Binary.natural,List.append_assoc,← Binary.unary_length,List.drop_left]
  constructor
  · apply (r.take k).change
    intro x
    simpa only [Controller.length_field] using (List.take_left (l₁:=Controller.field ((v x).log2+1) (v x)) (l₂:=u x))
  · apply (r.drop k).change
    intro x
    simpa only [Controller.length_field] using (List.drop_left (l₁:=Controller.field ((v x).log2+1) (v x)) (l₂:=u x))

theorem nat_bit (h : Fast w (fun x => Controller.field ((v x).log2+1) (v x)))
    (k : Fast w b) : Knows w (fun x => (v x).testBit (Controller.value (b x))) := by
  have i : Len w (fun x => min (Controller.value (b x)) ((v x).log2+1)) := by
    apply Fast.change ((k.pair h).call SectionI.Reg.unaryClampW_polyTime)
    intro x
    rw [SectionI.Reg.unaryClampW_spec,←GateInit.conv,Controller.length_field]
    rfl
  exact bitTag ((h.drop i).sign.change fun x => congrArg (fun y => [y]) (bit_of_field _ _))

theorem rat_parts (h : Fast w (fun x => Binary.rational (q x))) :
    Knows w (fun x => decide ((q x).num < 0)) ∧
    Fast w (fun x => Controller.field ((q x).num.natAbs.log2+1) (q x).num.natAbs) ∧
    Fast w (fun x => Controller.field ((q x).den.log2+1) (q x).den) := by
  have a := nat_split (v:=fun x => (q x).num.natAbs)
    (u:=fun x => Binary.natural (q x).den) h.tail
  have c := nat_split (v:=fun x => (q x).den) (u:=fun _ => [])
    (a.2.change fun _ => (List.append_nil _).symm)
  exact ⟨bitTag h.sign,a.1,c.1⟩

theorem stamp_time (h : Fast w (fun x => Binary.rational (q x))) (k : Fast w b) :
    Knows w (fun x => stamp (Controller.value (b x)) (q x)) := by
  obtain ⟨s,a,d⟩ := rat_parts h
  let combine (t : Bool × Bool × Bool) : Stamp :=
    (if t.1 then false else t.2.1,if t.1 then t.2.1 else false,t.2.2)
  apply Fast.change (changeTag (knowsPair s (knowsPair (nat_bit a k) (nat_bit d k))) combine)
  intro x
  congr 1
  by_cases e : (q x).num < 0
  · simp [combine,stamp,e,show (q x).num.toNat = 0 by omega,
      show (-(q x).num).toNat = (q x).num.natAbs by omega]
  · simp [combine,stamp,e,show (q x).num.toNat = (q x).num.natAbs by omega,
      show (-(q x).num).toNat = 0 by omega]

theorem equal_rat {r : X → ℚ} (h : Fast w (fun x => Binary.rational (q x)))
    (d : Fast w (fun x => Binary.rational (r x))) :
    Knows w (fun x => decide (q x = r x)) := by
  have inj : Function.Injective Binary.rational :=
    fun a b e => (Binary.rational_read a b [] [] (congrArg (· ++ []) e)).1
  apply Fast.change (bitTag (h.eq d))
  intro x
  simp [inj.eq_iff]

theorem nonpos_time (h : Fast w (fun x => Binary.rational (q x))) :
    Knows w (fun x => decide (q x ≤ 0)) := by
  have a := equal_rat (r:=fun _ => 0) h (Fast.const _)
  apply Fast.change (changeTag (knowsPair (rat_parts h).1 a) (fun t => t.1 || t.2))
  intro x
  have e : (q x).num < 0 ↔ q x < 0 := by rw [← not_le, Rat.num_nonneg,not_le]
  simp [e,le_iff_lt_or_eq]

end Bloom.Search.RealSpace.Radical.Uniform

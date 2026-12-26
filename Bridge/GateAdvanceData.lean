import Bridge.GateInit
import ConvexUnfolding.Machines.Arithmetic.RegisteredBinarySubtract

namespace Bridge.GateAdvance
open Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps
open TargetRuntime.BinaryArithmetic SectionG.HullIndexing GateInit

def mesh (z : Word) := TotalSpace.base (firstWord z)
abbrev m (z : Word) := Wire.Width (mesh z)

def span (z : Word) := GateInit.cells (firstWord z)
def short (z : Word) := GateInit.width (firstWord z)

theorem mesh_poly : PolyTime mesh := base_poly.comp firstWord_polyTime
theorem short_poly : PolyTime short := width_poly.comp firstWord_polyTime
theorem span_poly : PolyTime span := cells_poly.comp firstWord_polyTime
@[simp] theorem short_size (z : Word) : (short z).length = m z := width_eq _
@[simp] theorem span_size (z : Word) : (span z).length = m z+2 := cells_eq _

def Flag (b : Word → Bool) : Prop := PolyTime (fun z => [b z])
def Num (x : Word → Nat) : Prop := ∃ f : Word → Word, PolyTime f ∧ ∀ z, value (f z) = x z
def Mask (a : ∀ z, Masks.Mask (m z)) : Prop := PolyTime (fun z => hinges (a z))

variable {x y : Word → Nat} {a b : ∀ z, Masks.Mask (m z)}
    {u v : Word → Bool}

theorem Flag.const (p : Bool) : Flag (fun _ => p) := const_poly _
theorem Flag.nat (p : Flag u) : Num (fun z => (u z).toNat) := by
  refine ⟨_,p,fun z => ?_⟩
  dsimp only
  cases u z <;> rfl

theorem Flag.or (p : Flag u) (q : Flag v) : Flag (fun z => u z || v z) :=
  bool_poly (· || ·) p q

theorem Num.fixed (i : Nat) : Num (fun _ => i) := by
  refine ⟨_,const_poly (Controller.field i i), fun _ => ?_⟩
  rw [←conv,Controller.value_field i i (Nat.lt_two_pow_self (n:=i))]

theorem Num.of_word {f : Word → Word} (p : PolyTime f) : Num (fun z => Controller.value (f z)) :=
  ⟨f,p,fun z => (conv (f z)).symm⟩

theorem Num.field (p : Num x) : PolyTime (fun z => Controller.field (m z+2) (x z)) := by
  obtain ⟨f,fast,ok⟩ := p
  refine polyTime_congr (fun z => ?_) (field_poly span_poly fast)
  rw [span_size,ok]

theorem Num.eq (p : Num x) (q : Num y) : Flag (fun z => decide (x z = y z)) := by
  obtain ⟨f,fp,hf⟩ := p
  obtain ⟨g,gp,hg⟩ := q
  unfold Flag
  refine polyTime_congr (fun z => ?_) (eqNatW_polyTime _ _ fp gp)
  rw [eqNatW_spec,hf,hg]

theorem Num.beq (p : Num x) (q : Num y) : Flag (fun z => x z == y z) := by
  unfold Flag
  refine polyTime_congr (fun _ => ?_) (p.eq q)
  congr 1

theorem Num.pred (p : Num x) : Num (fun z => x z-1) := by
  obtain ⟨f,fast,ok⟩ := p
  refine ⟨_,polyTime_comp (g:=subtractWord) subtractWord_polyTime
    (pair_poly fast (const_poly [true])),fun z => ?_⟩
  rw [subtractWord,PairArithmetic.wordFunction_pair,subtract_value,ok]
  rfl

theorem power : Num (fun z => 2 ^ m z) := by
  refine ⟨_,cat_poly (repeat_poly false short_poly) (const_poly [true]),fun z => ?_⟩
  have zero (i : Nat) : value (List.replicate i false) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ,value,bit,ih]
  rw [value_append,zero,List.length_replicate,short_size]
  simp [value,bit]

theorem field_decode (k n : Nat) :
    List.ofFn (Masks.decode k n) = Controller.field k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ,Controller.field,←ih]
    congr 1
    · apply Bool.eq_iff_iff.mpr
      simp [Masks.decode,Nat.testBit_zero]
    · apply congrArg List.ofFn
      funext i
      simp [Masks.decode,Nat.testBit_succ]

theorem Num.mask (p : Num x) : Mask (fun z => Masks.decode (m z) (x z)) := by
  obtain ⟨f,fast,ok⟩ := p
  unfold Mask
  refine polyTime_congr (fun z => ?_) (map_poly Bool.not (field_poly short_poly fast))
  rw [short_size,ok,←field_decode,List.map_ofFn]
  rfl

theorem Mask.field (p : Mask a) :
    PolyTime (fun z => Controller.field (m z+2) (Masks.pack _ (a z))) :=
  polyTime_congr (fun _ => (mask_field _).symm)
    (cat_poly (map_poly Bool.not p) (const_poly _))

theorem Mask.eq (p : Mask a) (q : Mask b) : Flag (fun z => decide (a z = b z)) := by
  unfold Flag
  refine polyTime_congr (fun z => ?_) (eq_poly p q)
  congr 1
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨hinges_injective,congrArg hinges⟩

theorem Mask.gate (r : Rule) (p : Mask a) (q : Mask b) :
    Flag (fun z => Execution.gate r (mesh z) (a z) (b z)) := by
  unfold Flag
  refine polyTime_congr (fun z => ?_) (polyTime_comp (g:=GateBit.full r)
    (GateBit.full_poly r) (pair_poly mesh_poly (pair_poly p q)))
  dsimp only
  rw [Execution.gate_eq]
  exact GateBit.full_edge _ _ _ _

end Bridge.GateAdvance

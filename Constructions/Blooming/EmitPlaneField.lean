import Blooming.RawSolidDeterminants
import Blooming.IntegerHull
import Blooming.CornerAngle
import Blooming.SearchRat

namespace Bloom.Plan.EmitPlane
open Pattern Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord ratWord_represents)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionF.SignedRationalField (ratAdd_polyTime ratSub_polyTime ratMul_polyTime)
open SectionF.SupportingPlaneProgram (Represents)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Target (PointQ)
noncomputable section
variable {X Y : Type} {w : X → Word} {v : Y → Word} {a b : X → ℚ} {n : X → Nat}

abbrev Q (w : X → Word) (a : X → ℚ) := Fast w (fun x => ratWord (a x))

theorem Q.via (p : Q w a) (f : Y → X) (h : Fast v (fun y => w (f y))) :
    Q v (fun y => a (f y)) := Fast.via p f h

theorem Q.const (q : ℚ) : Q w (fun _ => q) := Fast.const _
theorem Q.add (p : Q w a) (r : Q w b) : Q w (fun x => a x + b x) :=
  (((p.pair r).call ratAdd_polyTime).call normW_polyTime).change fun x =>
    normW_ratWord (Represents.add (ratWord_represents (a x)) (ratWord_represents (b x)))
theorem Q.sub (p : Q w a) (r : Q w b) : Q w (fun x => a x - b x) :=
  (((p.pair r).call ratSub_polyTime).call normW_polyTime).change fun x =>
    normW_ratWord (Represents.sub (ratWord_represents (a x)) (ratWord_represents (b x)))
theorem Q.mul (p : Q w a) (r : Q w b) : Q w (fun x => a x * b x) :=
  (((p.pair r).call ratMul_polyTime).call normW_polyTime).change fun x =>
    normW_ratWord (Represents.mul (ratWord_represents (a x)) (ratWord_represents (b x)))
theorem Q.inv (p : Q w a) : Q w (fun x => (a x)⁻¹) := by
  apply ((p.call SectionI.Reg.ratInvTotalW_polyTime).call normW_polyTime).change
  intro x
  dsimp only
  rw [← one_div]
  exact normW_ratWord (SectionI.Reg.represents_invTotal (ratWord_represents (a x)))

theorem target_nat (k : Nat) : Target.natural k = true :: Search.Binary.natural k := by
  simp only [Target.natural,Search.Binary.natural,Search.Binary.unary,
    Search.Binary.field_eq,List.replicate_succ,List.cons_append,List.append_assoc]
  rfl

theorem target_bits (p : Fast w (fun x => SectionI.Reg.natBits (n x))) :
    Fast w (fun x => Target.natural (n x)) := by
  apply ((Fast.const [true]).cat p.natural).change
  intro x
  rw [target_nat]
  rfl

theorem Q.print (h : Q w a) : Fast w (fun x => Target.scalar (a x)) := by
  have s := h.call firstWord_polyTime
  have parts := h.call secondWord_polyTime
  simp only [ratWord,SectionE.SignedRationalNormalization.encode,
    firstWord_pair,secondWord_pair] at s parts
  have u := parts.call firstWord_polyTime
  have d := parts.call secondWord_polyTime
  simp only [firstWord_pair,secondWord_pair] at u d
  exact s.cat ((target_bits u).cat (target_bits d))

open SectionG.HullIndexing (binOf binOf_polyTime binOf_value)
open SectionE.SignedRationalNormalization (encode signedValue)

theorem from_binary {z : X → Word} (p : Fast w z) :
    Q w (fun x => (TargetRuntime.BinaryArithmetic.value (z x) : ℚ)) := by
  apply (((Fast.const [false]).pair (p.pair (Fast.const [true]))).call normW_polyTime).change
  intro x
  apply normW_ratWord
  refine ⟨false,z x,[true],rfl,by decide,?_⟩
  have e : TargetRuntime.BinaryArithmetic.value [true] = 1 := rfl
  simp [signedValue,e,Rat.mkRat_eq_divInt]

theorem from_unary (p : Len w n) : Q w (fun x => (n x : ℚ)) := by
  apply Fast.change (from_binary (p.call binOf_polyTime))
  intro x
  simp [binOf_value,rep]

theorem number_time (p : Len w n) : Fast w (fun x => Target.natural (n x)) := by
  have e := ((from_unary p).call secondWord_polyTime).call firstWord_polyTime
  simp only [ratWord,SectionE.SignedRationalNormalization.encode,firstWord_pair,
    secondWord_pair,Rat.num_natCast,Int.natAbs_natCast] at e
  exact target_bits e

end
end Bloom.Plan.EmitPlane

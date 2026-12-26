import Blooming.CommandFractionSum

namespace Bloom.Plan.EmitPlane
open Search.Binary.Gen
open Complexity ConvexUnfolding Bridge GateInit
open SectionE.RegisteredPairMaps SectionF.RegisteredListFold TargetRuntime.BinaryArithmetic
open Compact Compact.Emit
noncomputable section

theorem denominator_time :
    Q encode (fun d => (denominator (register d) : ℚ)) := by
  have n := Q.add (from_unary data_time) (Q.const 1)
  have k := Q.add (Q.mul (Q.const 120000000) (Q.mul n n)) (Q.const 1)
  apply Fast.change (Q.mul total_time k)
  intro x
  simp only [denominator,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]

theorem fraction_rational :
    Q encode (fun d => Compact.fraction d.G d.a d.b) := by
  apply Fast.change (Q.mul fee_time (Q.inv denominator_time))
  intro x
  dsimp only
  rw [Compact.fraction,stop_ratio,Rat.divInt_eq_div]
  simp only [Int.cast_natCast,div_eq_mul_inv]
  rfl

theorem fraction_time : Fast Compact.Emit.encode
    (fun d => Target.scalar (Compact.fraction d.G d.a d.b)) :=
  Q.print fraction_rational

end
end Bloom.Plan.EmitPlane

import Blooming.EmitPlaneOrdered
import Blooming.AngularSmallRound

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Compact.Emit
open Target (PointQ)
open Cert.Ref.Axes (Group)
noncomputable section

open SectionI.Reg (natBits natBits_value)
open TargetRuntime.BinaryArithmetic (value_lt_pow_length)

def demand (q : ℚ) := 80 + (natBits q.den).length

theorem demand_bound {q : ℚ} (h : 0 < q) :
    2^80 * Scale.dyadic (demand q) ≤ (q:ℝ) := by
  have v := value_lt_pow_length (natBits q.den)
  rw [natBits_value] at v
  have u : (q.den:ℝ) ≤ 2^(natBits q.den).length := by exact_mod_cast v.le
  have p : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have a : 1 ≤ (q.num:ℝ) := by exact_mod_cast (show 1 ≤ q.num by have := Rat.num_pos.mpr h; omega)
  rw [Scale.dyadic,demand,pow_add,← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ)^80 ≠ 0)]
  rw [Rat.cast_def]
  exact div_le_div₀ (zero_le_one.trans a) a p u

theorem demand_fast {X : Type} {w : X → Word} {f : X → ℚ} (h : Q w f) :
    Len w (fun x => demand (f x)) := by
  have a := (h.call secondWord_polyTime).call secondWord_polyTime
  simp only [ratWord,SectionE.SignedRationalNormalization.encode,secondWord_pair] at a
  exact (Len.const 80).add a.len

def digits (c : ℚ) (v : Fixed) := demand (step c v ^ 6)

theorem digits_time (c : ℚ) : Len encode (digits c) := demand_fast (power (step_time c) 6)

theorem digits_bound {c : ℚ} (h : 0 < c) (v : Fixed) :
    2^80 * Scale.dyadic (digits c v) ≤ (step c v:ℝ)^6 := by
  have p : 0 < (MachineGraph.scaleBudget (register v):ℚ) := by
    exact_mod_cast (show 0 < MachineGraph.scaleBudget (register v) from Scale.terminal_budget _)
  rw [← Rat.cast_pow]
  exact demand_bound (by unfold step; positivity)

end
end Bloom.Plan.EmitPlane.Instrument

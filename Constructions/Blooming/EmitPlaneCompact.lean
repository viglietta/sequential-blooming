import Blooming.EmitPlaneUniform
import Blooming.CornerLegacy

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

open Filter Topology
local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

theorem compact : IsCompact region := by
  let I (i : Param) := Set.Icc (((bounds i).lo:ℝ)/Cert.grid) (((bounds i).hi:ℝ)/Cert.grid)
  have e : region = {x : Point | ∀ i, x i ∈ I i} := by
    ext x
    change (∀ i, (bounds i).Holds (x i * (Cert.grid:ℝ))) ↔ ∀ i, x i ∈ I i
    simp [Cert.Box.Holds,I,div_le_iff₀ scale_pos,le_div_iff₀ scale_pos]
  rw [e]
  exact isCompact_pi_infinite fun _ => isCompact_Icc

theorem lift_small {I : Type} (time : I → ℚ) (input : I → Fixed) (P : I → Prop)
    (pass : ∀ (e : ℕ → I) (x : Point), x ∈ region →
      (∀ i, 0 < time (e i) ∧ time (e i) ≤ limit) →
      Tendsto (fun i => (time (e i):ℝ)) atTop (𝓝 0) →
      (∀ k, Tendsto (fun i => (agent (time (e i)) (input (e i)) k:ℝ)) atTop (𝓝 (x k))) →
      ∀ᶠ i in atTop, P (e i)) :
    ∃ b : ℚ, 0 < b ∧ b ≤ limit ∧ ∀ i, 0 < time i → time i ≤ b → P i := by
  by_contra! bad
  have z (n : ℕ) := bad (min limit (1/((n:ℚ)+1)))
    (lt_min limit_pos (by positivity)) (min_le_left ..)
  choose u a b d using z
  have small (n : ℕ) := le_min_iff.mp (b n)
  have t : Tendsto (fun n => (time (u n):ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · intro n
      change (0:ℝ) ≤ time (u n)
      exact_mod_cast (a n).le
    intro n
    change (time (u n):ℝ) ≤ 1/((n:ℝ)+1)
    simpa using (Rat.cast_le (K:=ℝ)).mpr (small n).2
  let roots (n : ℕ) := cast (agent (time (u n)) (input (u n)))
  obtain ⟨x,hx,f,w,r⟩ := compact.tendsto_subseq (x:=roots)
    (fun _ => agent_ok _ _)
  have q := pass (u ∘ f) x hx (fun i => ⟨a _,(small _).1⟩)
    (t.comp w.tendsto_atTop) (tendsto_pi_nhds.mp r)
  obtain ⟨i,j⟩ := q.exists
  exact d (f i) j

end
end Bloom.Plan.EmitPlane.Instrument.Forge

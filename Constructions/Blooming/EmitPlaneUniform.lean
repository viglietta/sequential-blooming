import Blooming.EmitPlaneTargetsBound

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

open Scale (dyadic)
open Correct (readings)
local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)
def limit : ℚ := 1/10^50

theorem limit_pos : 0 < limit := by norm_num [limit]
theorem limit_le : limit ≤ 1/4096 := by norm_num [limit]

def agent (c : ℚ) (v : Fixed) := point c v (command c v)
theorem agent_ok (c : ℚ) (v : Fixed) : cast (agent c v) ∈ region := inside c v _
theorem agent_fast (c : ℚ) (i : Param) : Q encode (fun v => agent c v i) :=
  Correct.solution_fast (s:=fun v => safe (command c v))
    (fun i => Reference.clamp_fast tiny (command_fast c i))
    (fun _ => valid _) (digits_time c) i

variable {c : ℚ} (pos : 0 < c) (lim : c ≤ limit)
include pos lim

theorem natural (v : Fixed) : Admissible (command c v) := by
  intro i
  have k := lim.trans limit_le
  have r := (Instrument.small pos (k.trans (by norm_num)) v).tiny
  have h : (c:ℝ) ≤ (limit:ℝ) := by exact_mod_cast lim
  have a := bound pos k v i
  norm_num [limit,Cert.grid] at h ⊢
  linarith only [a,r,h]

theorem no_clip (v : Fixed) : safe (command c v) = command c v :=
  safe_eq (natural pos lim v)

theorem calibrated (v : Fixed) :
    ‖readings (command c v) (cast (agent c v))‖ ≤ dyadic (digits c v) := by
  rw [agent,point,no_clip pos lim]
  exact Correct.residual (natural pos lim v) _

theorem error (v : Fixed) (i : Param) :
    (2:ℝ)^80 * |readings (command c v) (cast (agent c v)) i| ≤ (step c v:ℝ)^6 := by
  have q := at_coord (calibrated pos lim v) i
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr q) (by norm_num)).trans (digits_bound pos v)

theorem exact (v : Fixed) :
    ∃! x, x ∈ region ∧ readings (command c v) x = 0 :=
  Correct.solve_real (natural pos lim v)

theorem proximity (v : Fixed) {x : Point} (hx : x ∈ region) (e : readings (command c v) x = 0) :
    dist (cast (agent c v)) x ≤ rad * dyadic (digits c v) := by
  rw [agent,point,no_clip pos lim]
  exact Correct.solution_error (natural pos lim v) _ hx e

end
end Bloom.Plan.EmitPlane.Instrument.Forge

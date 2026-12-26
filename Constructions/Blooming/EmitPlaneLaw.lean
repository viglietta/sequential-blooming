import Blooming.EmitPlanePack
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

theorem assemble {m : ℕ} (b : Seed m) (dr dd db : ℚ)
    (w : Cert.Brackets zone (bind b dr dd db)) (k : 0 < (b.κ:ℝ))
    (e : 0 < (b.η:ℝ)) (z : 0 < b.taper) (p : b.pMix < b.rMix) :
    Facts (bind b dr dd db) := by
  have l := w Code.p
  have r := w Code.r
  norm_num [Cert.Box.Holds,zone,between,Cert.grid] at l r
  exact ⟨w,e,k,(Rat.cast_pos (K:=ℝ)).mpr z,by linarith only [l],by linarith only [r],
    (Rat.cast_lt (K:=ℝ)).mpr p,rfl,rfl⟩

theorem strict_stage {c : ℚ} (pos : 0 < c) (lim : c ≤ limit) (v : Fixed)
    (x : RPoint) (h : Reference.cast x ∈ region) :
    (stage c v x).pMix < (stage c v x).rMix :=
  Blend.order pos (lim.trans limit_le) v (y:=x .y)
    (Blend.band (x:=Reference.cast x) h (by simp [Reference.cast]))

theorem stage_eq (c : ℚ) (v : Fixed) : stage c v (agent c v) = output c v := rfl

theorem facts {c : ℚ} (pos : 0 < c) (lim : c ≤ limit) (v : Fixed) : Facts (raw c v) := by
  obtain ⟨k,e,_⟩ := delay pos lim v
  have u := strict_stage pos lim v _ (agent_ok c v)
  rw [stage_eq] at u
  exact assemble (output c v) _ _ _ (all_boxes pos lim v) k e
    (output_profile pos (lim.trans limit_le) v).pos u

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

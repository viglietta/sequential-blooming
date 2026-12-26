import Blooming.EmitPlaneGather
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

variable {c : ℚ} (pos : 0 < c) (lim : c ≤ limit)
include pos lim

theorem all_boxes (v : Fixed) : Cert.Brackets zone (raw c v) := by
  have x := agent_ok c v
  have p : 80 ≤ digits c v := by unfold digits demand;omega
  have sig := box_basic c v _ x p
  rw [config_eq] at sig
  obtain ⟨vu,ar,ad,as',ac,px,py,pz,ax⟩ := sig
  obtain ⟨l,r,u,y⟩ := angle_values pos lim v
  obtain ⟨dr,dd,db⟩ := ratios pos lim v
  obtain ⟨_,_,f,g,τ,δ⟩ := delay pos lim v
  have z := Blend.cap_step pos (lim.trans limit_le) v
  have t := Instrument.small pos (lim.trans (limit_le.trans (by norm_num))) v
  have h : (c:ℝ) ≤ (limit:ℝ) := by exact_mod_cast lim
  norm_num [limit] at h
  have j : (step c v:ℝ) ≤ 1/10^25 := by linarith only [h,t.tiny]
  apply gather
  · exact vu
  · exact ar
  · exact ad
  · exact as'
  · exact ac
  · exact l
  · exact r
  · exact u
  · exact little g
  · exact little f
  · exact little τ
  · exact little δ
  · exact y
  · exact little dr
  · exact little dd
  · exact little db
  · exact px
  · exact py
  · exact pz
  · exact little (z.1.trans j)
  · exact little (z.2.trans j)
  · exact ax

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

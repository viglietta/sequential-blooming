import Blooming.PanelSwivel

namespace Bloom.Plan.MeshCert.Accuracy.Swivel
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
open Target Pattern
open Cert.Ref.Panel (pt U)
open Reference (truth)
open Trace (Flag)
open Finish.Chain
open Angular.Sense.Local (dim)
variable {x : Sample}

open Blend
open Trend (refAt digitsAt within)
abbrev delta (c : α → ℚ) (X : α → Sample) (i : α) := (turnBy (c i) (X i).input:ℝ)
abbrev beta (c : α → ℚ) (X : α → Sample) (i : α) :=
  (Blend.add (Forge.agent (c i) (X i).input .y) (turnBy (c i) (X i).input):ℝ)
variable (g : Trend ℱ c X truth)
include g

theorem reach (i : α) : 0 < delta c X i ∧ delta c X i ≤ 1/10^25 := by
  have z := Blend.turn_bounds (g.pos i) ((g.lim i).trans Forge.limit_le) (X i).input
  have m := (Instrument.small (g.pos i) ((g.lim i).trans (Forge.limit_le.trans (by norm_num))) (X i).input).tiny
  have ct : (c i : ℝ) ≤ (Forge.limit:ℝ) := by exact_mod_cast g.lim i
  norm_num [Forge.limit] at ct
  exact ⟨z.1, by unfold delta;linarith only [m,z,ct]⟩

omit g in
theorem beta_eq (i : α) :
    beta c X i = (refAt c X i .y + delta c X i)/(1-refAt c X i .y * delta c X i) := by
  simp only [beta,Blend.add,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_mul,Rat.cast_sub]
  rfl

theorem beta_band (i : α) : Blend.Band (beta c X i) := by
  apply Blend.band (within (c:=c) (X:=X) i)
  have b := Blend.band (within (c:=c) (X:=X) i) (t:=refAt c X i .y) (by norm_num)
  have t := reach g i
  generalize hy : refAt c X i .y = y at b
  rw [beta_eq,hy]
  have r := mul_le_mul b.2 t.2 t.1.le (by norm_num)
  have l := mul_nonneg (show 0 ≤ y by linarith only [b.1]) t.1.le
  have z : 0 < 1 - y * delta c X i := by linarith only [r]
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ z]
    linarith only [t.1,l,r,mul_nonneg (show 0 ≤ y by linarith only [b.1]) l]
  rw [sub_le_iff_le_add,div_le_iff₀ z]
  linarith only [t.2,r,mul_le_mul b.2 r l (by norm_num)]

theorem weightP : Near ℱ (precision X)
    (fun i => P (X i)) (fun i => fraction (beta c X i)) (fraction (truth .y)) := by
  have t := turn_limit (α₀:=c) (ℱ:=ℱ) (input:=fun i => (X i).input)
    (Eventually.of_forall fun i => ⟨g.pos i,(g.lim i).trans Forge.limit_le⟩)
    (step_limit (fun i => (X i).input) (Eventually.of_forall g.pos) g.tend)
  have r := g.root .y
  have z := (r.add t).div ((r.mul t).const_sub 1) (by norm_num)
  rw [add_zero,mul_zero,sub_zero,div_one] at z
  have u : Tendsto (beta c X) ℱ (𝓝 (truth .y)) :=
    z.congr' (Eventually.of_forall fun i => (beta_eq i).symm)
  have y := Near.same (precision X) u
  have a := g.weight_left.mul ((((Near.const _ _ 1).sub (y.mul y)).mul
    ((Near.const _ _ 81).mul g.weight_right)).add ((Near.const _ _ 8460).mul y))
  have m := a.div (a.add ((Near.const _ _ 2).mul y))
    (Blend.positive (Blend.band g.box (t:=truth .y) (by norm_num))).ne'
  refine m.change ?_ (fun _ => rfl) rfl
  intro i
  rw [P,g.eq i]
  change _ = ((j (digitsAt c X i) (Blend.add (Forge.agent (c i) (X i).input .y)
    (turnBy (c i) (X i).input)):ℚ):ℝ)
  simp only [j,A,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

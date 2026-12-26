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

theorem aroundC (o : Order x) : Turns x .C (joint x 1 (R x)) := by
  apply turns (rowC o).thin
  · rw [show x.specimen.index .C = idxC x from rfl,parentC]
    exact (rowR x).thin
  · apply sub_eq_zero.mp
    rw [unitF,root]
    have z := (joint_on o 1 (R x)).1
    simp only [form,one_mul,sub_self,zero_mul,add_zero,mul_zero,at_front] at z
    rw [(mul_eq_zero.mp z).resolve_left o.scale.ne',mul_zero]
  rw [show x.specimen.index .C = idxC x from rfl,parentC,idxR]
  apply sub_eq_zero.mp
  rw [based _ _ (.inr rfl)]
  exact mul_eq_zero_of_right _ (joint_on o _ _).2

theorem aroundP (o : Order x) : Turns x .P (joint x (P x) 0) := by
  apply turns (rowP x).thin
  · rw [show x.specimen.index .P = idxP x from rfl,parentP,(Start.base x).1]
    exact (rowH x).thin
  · apply sub_eq_zero.mp
    rw [unitF,based _ _ (.inl rfl)]
    exact mul_eq_zero_of_right _ (joint_on o _ _).1
  rw [show x.specimen.index .P = idxP x from rfl,parentP,(Start.base x).1,(Start.base x).2,
    on_base,mul_zero,neg_zero]

variable (g : Trend ℱ c X truth)
include g

theorem joints {a b : α → ℝ} {r s : ℝ} (ha : Tendsto a ℱ (𝓝 r)) (hb : Tendsto b ℱ (𝓝 s)) :
    Close ℱ (precision X) (fun i => joint (X i) (a i) (b i)) (fun _ => 0) 0 := by
  have m : Near ℱ (precision X) (fun i => ((X i).seed.cScale:ℝ)) (fun _ => Blend.C₀) Blend.C₀ :=
    g.weight_left.change (fun i => by rw [g.eq i];rfl) (fun _ => rfl) rfl
  have l := Near.same (precision X) ha
  have u := Near.same (precision X) hb
  have y := (g.eta_close.mul l).mul u
  have z := ((g.eta_close.mul ((Near.const _ _ 1).sub l)).mul ((Near.const _ _ 1).sub u)).div m
    (by unfold Blend.C₀;positivity)
  have t := (((Near.const _ _ 4230).mul y).add z).div (Near.const _ _ 1215) (by norm_num)
  exact ⟨t.change (fun _ => rfl) (fun i => by simp) (by simp),
    y.change (fun _ => rfl) (fun _ => by simp) (by simp),Near.const _ _ 0⟩

theorem jointR : Close ℱ (precision X) (fun i => joint (X i) (R (X i)) (P (X i)))
    (fun _ => 0) 0 := by
  obtain ⟨_,_,_,_,p,r⟩ := g.past.blend
  exact joints g r p

theorem jointP : Close ℱ (precision X) (fun i => joint (X i) (P (X i)) 0)
    (fun _ => 0) 0 := by
  obtain ⟨_,_,_,_,p,_⟩ := g.past.blend
  exact joints g p tendsto_const_nhds

theorem jointC : Close ℱ (precision X) (fun i => joint (X i) 1 (R (X i)))
    (fun _ => 0) 0 := joints g tendsto_const_nhds g.weightR.left

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

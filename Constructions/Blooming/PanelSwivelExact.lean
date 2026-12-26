import Blooming.PanelSwivelReach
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
open Trend (refAt within)
open Cert.Ref.Panel (parentC unitC perpF)

theorem oldpole (v : PhysicalTest.Point) : pt v Cert.Ref.F = pole := by
  rw [pole,(plane_vectors v).1,(plane_vectors truth).1]

theorem recover {n : V} (w : Spatial.sq n = 1) (a : dot n pole = 0) (t : ℝ) :
    dot pole (vector n (turn pole t n)) = t := by
  have z : 1+dot n (turn pole t n) ≠ 0 := by
    have y : dot n n = 1 := w
    rw [turn,dot_plus,dot_plus,dot_right,dot_right,cross_twice,dot_swap pole n,
      a,zero_smul,show dot pole pole = 1 from unit,one_smul,zero_sub,
      dot_swap n (cross pole n),orthogonal,mul_zero,add_zero,y,denom,unit,mul_one]
    have m : dot n (-n) = -1 := by rw [←neg_one_smul ℝ n,dot_right,y];ring
    rw [m]
    have p : 0 < 1+t^2 := by positivity
    field_simp
    ring_nf
    norm_num
    exact p.ne'
  rw [restore_axis w a z,dot_right,show dot pole pole = 1 from unit,mul_one]

theorem anchor (v : PhysicalTest.Point) : Spatial.sq (U v .P) = 1 ∧ dot (U v .P) pole = 0 := by
  rw [Cert.Ref.Panel.parentC,oldpole]
  refine ⟨(Spatial.norm (cayley ..)).trans (unitC _),?_⟩
  rw [dot_swap,axis_component,dot_swap,←oldpole v,perpF]

theorem delta_eq {z : ℚ} {d : Compact.Emit.Fixed} :
    (Blend.turnBy z d:ℝ) = 3*Angular.Sense.mark z d/4000 := by
  unfold Blend.turnBy Angular.Sense.mark Scale.eps τ
  push_cast
  ring

variable (g : Trend ℱ c X truth)
include g
theorem add_rot (i : α) :
    turn pole (beta c X i) (U (refAt c X i) .C) =
      turn pole (delta c X i) (U (refAt c X i) .P) := by
  have b := (Blend.band (within (c:=c) (X:=X) i) (t:=refAt c X i .y) (by norm_num)).2
  have a := reach g i
  have m : 1 + refAt c X i .y * (-delta c X i) ≠ 0 := by
    linarith only [mul_le_mul b a.2 a.1.le (by norm_num)]
  rw [Cert.Ref.Panel.parentC,oldpole]
  have r := compose unit (U (refAt c X i) .C) _ _ m
  rw [neg_neg,sub_neg_eq_add,mul_neg,←sub_eq_add_neg] at r
  rw [beta_eq]
  exact r

theorem fixedP :
    Close ℱ (precision X) (fun i => (X i).specimen.plane (some .P))
      (fun i => turn pole (delta c X i) (U (refAt c X i) .P)) (U truth .P) := by
  have m := weightP g
  have a := (Near.const _ _ 1).sub m
  have b := (g.axis_C.smul m).add ((Close.const _ _ ((0,-1,0):V)).smul a)
  have t := Trend.unit_mix g.box
  refine (b.unit t.1).change ?_ ?_ t.2
  · intro i
    rw [Trend.rowPlane]
    exact congrArg dir (Past.atMix (j:=.P) (.inl rfl) (X i)).1.symm
  intro i
  rw [←add_rot g i]
  have m := rotation (refAt c X i) (beta c X i) (beta_band g i)
  rw [oldpole] at m
  change dir (fraction (beta c X i) • U (refAt c X i) .C +
    (1-fraction (beta c X i)) • down) = _
  rw [m,dir_scale (scale_pos (beta_band g i))]
  exact Realize.unit_dir ((Spatial.norm (cayley ..)).trans (unitC _))

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

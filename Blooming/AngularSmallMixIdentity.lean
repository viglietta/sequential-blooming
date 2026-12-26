import Blooming.AngularSmallMixLimit

namespace Bloom.Plan.EmitPlane.Instrument.Blend
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {c : ℚ} {v : Fixed} {p : Nat} {y z : ℚ}
open Realize Filter Topology Spatial Target
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {w : Tangent.Point}
    {k : α → Nat} {ξ : α → ℚ} {input : α → Fixed} {α₀ : α → ℚ}

def down := real EmitPlane.Support.base.1

theorem plane_vectors (w : Tangent.Point) :
    pt w Cert.Ref.F = K₀⁻¹ • ((-2,0,15) : V) ∧
    U w .C = C₀ • ((-1215,4230,-162) : V) := by
  constructor
  · rw [Cert.Ref.F,Panel.unit_pt,dir]
    have e : pt w d0 = ((-2,0,15) : V) := by
      ext <;> norm_num [pt,vec,d0,Cert.Expr.point,Cert.Expr.eval]
    rw [e,mag,show Spatial.sq (-2,0,15) = 229 by norm_num [Spatial.sq,dot],one_div]
    rfl
  rw [(start w).2.2,dir]
  have e : wall = ((-1215,4230,-162) : V) := by norm_num [wall,real,EmitPlane.Support.fixedC]
  rw [e,mag,show Spatial.sq (-1215,4230,-162) = 19395369 by norm_num [Spatial.sq,dot],one_div]
  rfl

theorem basis (w : Tangent.Point) :
    (C₀*(81*K₀)) • cross (pt w Cert.Ref.F) (U w .C) =
      (4230*C₀) • U w .C + down := by
  have e : 0 < K₀ := by unfold K₀;positivity
  have s : 19395369*C₀^2 = 1 := by
    unfold C₀
    rw [inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [(plane_vectors w).1,(plane_vectors w).2,left_scale,cross_smul,smul_smul,
    show C₀ * (81*K₀) * K₀⁻¹ = 81*C₀ by field_simp]
  ext <;> norm_num [cross,down,real,EmitPlane.Support.base] <;> nlinarith only [s]

def scale (x : ℝ) := (C₀*(81*K₀))*(1+x^2)/(coeff₀ x + 2*x)

theorem scale_pos {x : ℝ} (b : Band x) : 0 < scale x := by
  have a := positive b
  unfold scale
  apply div_pos _ a
  unfold C₀ K₀
  positivity

theorem rotation (w : Tangent.Point) (x : ℝ) (b : Band x) :
    fraction x • U w .C + (1-fraction x) • down =
    scale x • turn (pt w Cert.Ref.F) x (U w .C) := by
  have a := positive b
  have k : 0 < 1+x^2 := by positivity
  have z : cross (pt w Cert.Ref.F) (cross (pt w Cert.Ref.F) (U w .C)) = -(U w .C) := by
    rw [cross_sq,dot_swap,Panel.perpF,Panel.unitF,zero_smul,one_smul,zero_sub]
  have e : down = (C₀*(81*K₀)) • cross (pt w Cert.Ref.F) (U w .C) -
      (4230*C₀) • U w .C := by rw [basis,add_sub_cancel_left]
  rw [e,turn,denom,Panel.unitF,mul_one,z]
  simp only [smul_add,smul_smul,smul_neg,smul_sub]
  have u : fraction x - (1-fraction x)*(4230*C₀) =
      scale x - scale x * (2*x^2/(1+x^2)) := by
    unfold fraction scale
    field_simp
    unfold coeff₀
    ring
  have t : (1-fraction x)*(C₀*(81*K₀)) = scale x * (2*x/(1+x^2)) := by
    unfold fraction scale
    field_simp
    ring
  rw [t]
  rw [← add_sub_assoc,add_comm,add_sub_assoc,← sub_smul,u,sub_smul]
  abel

end
end Bloom.Plan.EmitPlane.Instrument.Blend

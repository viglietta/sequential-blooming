import Blooming.EmitPlaneValues
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

def minorXY (a b : V3) := a.x*b.y - a.y*b.x
def beta := minorXY D C₀.1 / minorXY S C₀.1
def gamma := minorXY S D / minorXY S C₀.1
def alpha := k .cot - beta

theorem nonsingular : Cert.Expr.positive zone (minorXY S C₀.1) = true := by decide +kernel

theorem expansion {x y z : Spatial.V} (t : x.1*z.2.1 - x.2.1*z.1 ≠ 0)
    (p : Spatial.V) (a : p.2.2 ≠ 0) (u : dot x p = 0)
    (v : dot y p = 0) (w : dot z p = 0) :
    y = ((y.1*z.2.1-y.2.1*z.1)/(x.1*z.2.1-x.2.1*z.1)) • x +
        ((x.1*y.2.1-x.2.1*y.1)/(x.1*z.2.1-x.2.1*z.1)) • z := by
  let A := (y.1*z.2.1-y.2.1*z.1)/(x.1*z.2.1-x.2.1*z.1)
  let B := (x.1*y.2.1-x.2.1*y.1)/(x.1*z.2.1-x.2.1*z.1)
  have f : y.1 = A*x.1+B*z.1 := by unfold A B; rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff t]; ring
  have g : y.2.1 = A*x.2.1+B*z.2.1 := by unfold A B; rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff t]; ring
  refine Prod.ext f (Prod.ext g ?_)
  change y.2.2 = A*x.2.2+B*z.2.2
  apply mul_right_cancel₀ a
  unfold dot at u v w
  linear_combination v - A*u - B*w - p.1*f - p.2.1*g

variable {a : Input}

theorem axis_eq (h : Cert.Brackets zone a) :
    tripleVal a D = read a beta • tripleVal a S + read a gamma • tripleVal a C₀.1 := by
  have det := (Cert.Expr.pos Cert.realRoot h nonsingular).ne'
  apply expansion (x:=tripleVal a S) (y:=tripleVal a D)
    (z:=tripleVal a C₀.1) det (tripleVal a R₀)
  · change ((900:ℤ):ℝ) ≠ 0; norm_num
  · rw [S,tripleScale,dot_left,Sbase,tripleCross]
    simp only [dot,cross];ring
  · rw [D,tripleScale,dot_left,tripleCross]
    simp only [dot,cross];ring
  · norm_num [dot,R₀,C₀,tripleVal,read_ofNat a 1215,read_ofNat a 162,read_ofNat a 4230,read_ofNat a 81,read_ofNat a 900]

theorem axis_law (h : Cert.Brackets zone a) (u : a .alpha = read a alpha) :
    ∃ b : ℝ, actual a (some .V) = b • actual a (some .C) +
      (scheme a).a • actual a (some .Q) + (scheme a).τ • (scheme a).axis := by
  refine ⟨-read a gamma,Prod.ext ?_ ?_⟩
  · simp only [actual,table,scheme,pole,values,Prod.fst_add,Prod.smul_fst,tripleSub,
      tripleScale,read_k,u,alpha,read_sub,axis_eq h,read_neg,read_one]
    module
  · norm_num [actual,table,scheme,pole,values,C₀,read_ofNat a 750]
    ring

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

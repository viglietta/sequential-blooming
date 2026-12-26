import Blooming.RootCheck
import Blooming.Obstruction

namespace Bloom.Cert.Ref.PanelB
open Spatial
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable (x : Param → ℝ)

def P (p : Pt) : Spatial.V := vec (Expr.point realRoot x p)
def E (e : X) : ℝ := Expr.eval realRoot x e
theorem mk (a b c : X) : P x ⟨a,b,c⟩ = (E x a,E x b,E x c) := rfl
theorem nu (v : Nat) : E x (OfNat.ofNat v) = (v:ℝ) := by
  change ((Int.ofNat v):ℝ) = _
  simp
theorem add (v w : X) : E x (v + w) = E x v + E x w := rfl
theorem sub (v w : X) : E x (v - w) = E x v - E x w := rfl
theorem mul (v w : X) : E x (v * w) = E x v * E x w := rfl
theorem div (v w : X) : E x (v / w) = E x v / E x w := rfl
theorem neg (v : X) : E x (-v) = -E x v := rfl
theorem sqrt (v : X) : E x (.sqrt v) = Real.sqrt (E x v) := rfl
theorem norm (p : Pt) : E x (Ref.norm p) = Real.sqrt (Spatial.sq (P x p)) := rfl
theorem scale (s : X) (p : Pt) : P x (V.scale s p) = E x s • (P x p) := rfl
theorem dot (p q : Pt) : E x (V.dot p q) = Spatial.dot (P x p) (P x q) := rfl
theorem cross (p q : Pt) : P x (V.cross p q) = Spatial.cross (P x p) (P x q) := rfl
theorem plus (p q : Pt) : P x (p+q) = P x p + P x q := rfl
theorem minus (p q : Pt) : P x (p-q) = P x p - P x q := rfl
theorem unit (p : Pt) : P x (Ref.unit p) = (1/Real.sqrt (Spatial.sq (P x p))) • P x p := by
  unfold Ref.unit
  rw [scale,div,nu,norm,Nat.cast_one]

attribute [local simp] mk nu add sub mul div neg sqrt norm scale dot cross plus minus unit

theorem basisB : P x B.N = (200000,400000,0) := by
  simp only [B,base,old,cross,minus,mk,neg,nu x 0,nu x 200,nu x 2000,nu x 100,nu x 1000]
  norm_num [Spatial.cross]
theorem basisH : P x H.N = (0,-90072/5,0) := by
  simp only [H,base,old,cross,minus,mk,neg,div,nu x 0,nu x 2230,nu x 2200,nu x 3259,nu x 50,nu x 200,nu x 196,nu x 1259,nu x 4]
  norm_num [Spatial.cross]
theorem normalH : P x (Ref.unit H.N) = (0,-1,0) := by
  rw [unit,basisH]
  have s : Real.sqrt (Spatial.sq (0,-90072/5,0)) = 90072/5 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num [Spatial.sq,Spatial.dot]) (by norm_num)).mpr (by norm_num [Spatial.sq,Spatial.dot])
  rw [s]; norm_num

theorem normalB : P x (Ref.unit B.N) = (1/Real.sqrt 5,2/Real.sqrt 5,0) := by
  rw [unit,basisB]
  have s : Real.sqrt (Spatial.sq (200000,400000,0)) = 200000*Real.sqrt 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num [Spatial.sq,Spatial.dot]) (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num [Spatial.sq,Spatial.dot]
  rw [s]
  norm_num
  constructor <;> ring

theorem tangentNormal : P x Tangent.normalB = (1/Real.sqrt 5,2/Real.sqrt 5,0) := by
  simp only [Tangent.normalB,unit,mk,nu x 1,nu x 2,nu x 0]
  norm_num [Spatial.sq,Spatial.dot]
  ring

theorem mag : Real.sqrt (Spatial.sq (0,0,1/Real.sqrt 5)) = 1/Real.sqrt 5 := by
  apply (Real.sqrt_eq_iff_eq_sq (Spatial.nonneg _) (by positivity)).mpr
  simp [Spatial.sq,Spatial.dot,pow_two]

theorem half : E x Tangent.halfB = Real.sqrt 5+2 := by
  rw [Tangent.halfB,div,norm,cross,tangentNormal,sub,nu,dot,tangentNormal]
  simp only [Tangent.Y,mk,nu x 0,nu x 1]
  norm_num [Spatial.cross,Spatial.dot]
  rw [show (Real.sqrt 5)⁻¹=1/Real.sqrt 5 by simp,mag]
  have h : 0 < Real.sqrt 5-2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]
  have ne : (1:ℝ)-2/Real.sqrt 5 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt ((div_lt_iff₀ (by positivity)).mpr (by linarith)))
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
end
end Bloom.Cert.Ref.PanelB

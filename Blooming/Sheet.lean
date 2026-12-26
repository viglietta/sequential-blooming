module
public import Blooming.Frame
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace Bloom.Spatial
noncomputable section
structure Sheet where
  a : ℝ
  b : ℝ
  h : ℝ
namespace Sheet
def atP (f : Sheet) (x : V) := f.a*x.1+f.b*x.2.1+f.h
def residual (f : Sheet) (x : V) := x.2.2 - f.atP x
def raw (f : Sheet) : V := (-f.a,-f.b,1)
def len (f : Sheet) := Real.sqrt (1+f.a^2+f.b^2)
def up (f : Sheet) := f.len⁻¹ • f.raw
def slope (f : Sheet) := |f.a|+|f.b|

theorem length_sq (f : Sheet) : f.len^2 = 1+f.a^2+f.b^2 :=
  Real.sq_sqrt (by positivity)
theorem length_ge (f : Sheet) : 1 ≤ f.len := by
  have k : 0 ≤ f.len := Real.sqrt_nonneg _
  nlinarith [f.length_sq,sq_nonneg f.a,sq_nonneg f.b]

theorem length_le {f : Sheet} {μ : ℝ} (h : f.slope ≤ μ) : f.len ≤ 1+μ^2 := by
  unfold slope at h
  have : f.a^2 + f.b^2 ≤ μ^2 := by
    nlinarith [sq_abs f.a,sq_abs f.b,mul_nonneg (abs_nonneg f.a) (abs_nonneg f.b),
      mul_self_le_mul_self (by positivity) h]
  nlinarith [f.length_ge, f.length_sq, sq_nonneg (f.len-1)]

theorem up_sq (f : Sheet) : sq f.up = 1 := by
  have h : f.len ≠ 0 := by linarith [f.length_ge]
  simp [sq,dot,up,raw]
  field_simp
  nlinarith [f.length_sq]

end Sheet
structure Bend where
  child : Sheet
  parent : Sheet
  pin : V
  fixedC : child.residual pin = 0
  fixedP : parent.residual pin = 0
  r : ℝ
  lo : 0 ≤ r
  hi : r ≤ 1

namespace Bend
variable (b : Bend)
def delta (x : V) := b.child.atP x - b.parent.atP x
def variation := |b.child.a-b.parent.a|+|b.child.b-b.parent.b|
def scale := b.child.len*b.parent.len + dot b.child.raw b.parent.raw
def hinge : Hinge := ⟨b.pin,vector b.child.up b.parent.up⟩
def apply (x : V) := b.hinge.act b.r x

theorem scale_eq : b.scale =
    b.child.len*b.parent.len*(1+dot b.child.up b.parent.up) := by
  have l : b.child.len ≠ 0 := by linarith [b.child.length_ge]
  have r : b.parent.len ≠ 0 := by linarith [b.parent.length_ge]
  simp [scale,dot,Sheet.up]
  field_simp

theorem cross_eq (h : 0 < b.scale) :
    b.scale • b.hinge.w = cross b.child.raw b.parent.raw := by
  have l : b.child.len ≠ 0 := by linarith [b.child.length_ge]
  have r : b.parent.len ≠ 0 := by linarith [b.parent.length_ge]
  have n : 1+dot b.child.up b.parent.up ≠ 0 := by
    intro z
    rw [scale_eq,z,mul_zero] at h
    exact (lt_irrefl _ h)
  rw [scale_eq]
  change _ • ((1+dot b.child.up b.parent.up)⁻¹ • cross b.child.up b.parent.up) = _
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ n,mul_one]
  ext <;> simp [cross,Sheet.up] <;> field_simp

def gap (x y : V) := b.child.residual y + b.child.residual x
def sumΔ (x y : V) := b.delta y + b.delta x

theorem exact_equation (x : V) (pos : 0 < b.scale) :
    let y := b.apply x
    b.scale • (y-x) =
      b.r • (b.gap x y • b.parent.raw - (b.gap x y+b.sumΔ x y) • b.child.raw) := by
  intro y
  have e : y-x = b.r • cross b.hinge.w ((y-b.pin)+(x-b.pin)) := by
    have k := cayley b.hinge.w b.r (x-b.pin)
    unfold Equation at k
    have v : y-b.pin = turn b.hinge.w b.r (x-b.pin) := by
      change b.pin+_ - b.pin = _
      rw [add_sub_cancel_left]
      rfl
    rw [show y-x = y-b.pin-(x-b.pin) by rw [sub_sub_sub_cancel_right],v,k]
  have left (a c : V) (u : ℝ) : u • cross a c = cross (u • a) c := by
    ext <;> simp [cross] <;> ring
  have val (f : Sheet) (h : f.residual b.pin = 0) :
      dot f.raw ((y-b.pin)+(x-b.pin)) = f.residual y + f.residual x := by
    simp [Sheet.raw,dot,Sheet.residual,Sheet.atP] at h ⊢
    linarith
  have p : b.parent.residual y+b.parent.residual x = b.gap x y+b.sumΔ x y := by
    simp [Sheet.residual,gap,sumΔ,delta]; ring
  rw [e,smul_comm,left,cross_eq _ pos,double_cross,val _ b.fixedC,val _ b.fixedP,p]
  rfl

end Bend
end
end Bloom.Spatial
end

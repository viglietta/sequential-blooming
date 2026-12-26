import Blooming.AngularSmallSensePrices
import Blooming.AngularSmallSenseTarget
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}

open Cert.Ref.Axes (values det val)
def jump (a : Ridge) (r d : ℝ) : ℝ := a.mass * (d - Fan.breakAt a r)

theorem project (u : Probe) (h : axisDet u ≠ 0) :
    axisA u*u .px + axisB u*u .py + axisC u = u .a ∧
    axisA u*u .rx + axisB u*u .ry + axisC u = u .b ∧
    axisA u*u .tx + axisB u*u .ty + axisC u = u .c := by
  unfold axisC
  refine ⟨by ring,?_,?_⟩ <;> unfold axisA axisB <;>
    field_simp [h] <;> unfold axisDet <;> ring

private theorem affine (k a b h r d : ℚ) (na : a ≠ 0) (nb : b ≠ 0) :
    jump ⟨k*b,-a/b,-h/a⟩ r d = (k * (a*r+b*d+h):ℚ) := by
  unfold jump Fan.breakAt
  push_cast
  have aa : (a:ℝ) ≠ 0 := by exact_mod_cast na
  have bb : (b:ℝ) ≠ 0 := by exact_mod_cast nb
  field_simp
  ring

theorem jumps (c : ℚ) (t : Triangle p) (x : Hit) :
    let a := ridge c p x
    let e := Scale.eps (step c x.1)
    jump a (p .px) (p .py) = e * fee .a p x ∧
    jump a (p .rx) (p .ry) = e * fee .b p x ∧
    jump a (p .tx) (p .ty) = e * fee .c p x := by
  let u := pointData p x
  have f := values (fits t x)
  have d : (axisDet u:ℝ) = val (realData u) det := by unfold axisDet;push_cast;rfl
  have nd : axisDet u ≠ 0 := (Rat.cast_ne_zero (α:=ℝ)).mp (by rw [d];linarith only [f.1])
  have na : axisA u ≠ 0 := (Rat.cast_ne_zero (α:=ℝ)).mp (by
    rw [(axis_real u).1];linarith only [f.2.1])
  have nb : axisB u ≠ 0 := (Rat.cast_ne_zero (α:=ℝ)).mp (by
    rw [(axis_real u).2.1];linarith only [f.2.2.1])
  have aux (r z s : Cert.Ref.Axes.Slot) (j : axisA u * u r + axisB u * u z + axisC u = u s) :
      jump (ridge c p x) (u r) (u z) = Scale.eps (step c x.1) * fee s p x := by
    unfold ridge
    rw [affine _ _ _ _ _ _ na nb,j]
    push_cast
    unfold fee Scale.eps
    exact mul_assoc _ _ _
  obtain ⟨l,b,r⟩ := project u nd
  exact ⟨aux .px .py .a l,aux .rx .ry .b b,aux .tx .ty .c r⟩

end
end Bloom.Angular.Sense

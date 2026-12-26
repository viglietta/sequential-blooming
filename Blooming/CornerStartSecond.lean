import Blooming.CornerStartControl

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Pattern Target Filter Topology
open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (Axes Window)
open Realize (mag_nn mag_add mag_sub)
open Spatial.Branch (drift finish)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample}

namespace Start

variable {x : Sample}
open Angular.Fan (normal endNormal)

theorem basis (x : Sample) (y : V) :
    y = (dot (r x) y/Spatial.sq (r x)) • r x +
      (dot (d x) y/Spatial.sq (d x)) • d x +
      (dot (s x) y/Spatial.sq (s x)) • s x := by
  have m {a : V} {y : V} (h : 0 < Spatial.sq a) :
      dot a y / Spatial.sq a * dot a a = dot a y := div_mul_cancel₀ _ h.ne'
  apply x.profile.window.sound.chart_eq
  have t : dot (d x) (r x) = 0 := (dot_swap ..).trans (ortho x).1
  have z : dot (s x) (r x) = 0 := (dot_swap ..).trans (ortho x).2.1
  have h : dot (s x) (d x) = 0 := (dot_swap ..).trans (ortho x).2.2
  change (⟨dot (r x) y,dot (d x) y,dot (s x) y⟩ : Mesh.Frame.Point) =
    ⟨dot (r x) _,dot (d x) _,dot (s x) _⟩
  have mr : 0 < Spatial.sq (r x) := x.profile.window.rpos
  have md : 0 < Spatial.sq (d x) := x.profile.window.dpos
  simp only [dot_plus,dot_right,(ortho x).1,(ortho x).2.1,(ortho x).2.2,t,z,h,
    m mr,m md,m (magQ x),mul_zero,add_zero,zero_add]

theorem Control.back (b : Control x) {y : V} (h : Guard x y) :
    dot z y ≤ -1000 := by
  have m : 500 ≤ dot (r x) y / Spatial.sq (r x) :=
    (le_div_iff₀ (show 0 < Spatial.sq (r x) from x.profile.window.rpos)).mpr
      (by linarith only [h.radial,(lengths x).1])
  have t : dot (s x) y ≤ 0 := (within (x:=x) h.1).2.2
  have a : 0 ≤ dot (d x) y + x.slope * dot (s x) y := by
    rw [dot_swap,dot_swap (s x)];exact ((graph x).feasible x.valid.signs h.1).side
  have q : 0 ≤ dot (d x) y := by
    have p : 0 ≤ x.slope := x.profile.small.side.le
    linarith only [a,mul_nonpos_of_nonneg_of_nonpos p t]
  have v : 0 ≤ dot (d x) y / Spatial.sq (d x) := div_nonneg q (nonneg _)
  have e : dot (s x) y / Spatial.sq (s x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg t (nonneg _)
  rw [basis x y,dot_plus,dot_plus,dot_right,dot_right,dot_right]
  linarith only [mul_nonpos_of_nonneg_of_nonpos v b.depth.le,
    mul_nonpos_of_nonpos_of_nonneg e b.height.le,
    mul_le_mul_of_nonneg_left b.radial.le ((by norm_num : (0:ℝ) ≤ 500).trans m),m]

theorem Control.second (b : Control x) {y : V} (h : Guard x y) (t : Time) :
    dot ((body x).plane (idxZ x).succ) (((body x).hinge (idxW x)).act t.val y) <
    (body x).offset (idxZ x).succ := by
  have q : mag z ≤ 20 := by
    have g := mag_sq z
    norm_num [Spatial.sq,dot,z] at g
    unfold z
    nlinarith only [g]
  have e := (abs_le.mp (dot_bound q (b.shift h t))).2
  rw [dot_minus] at e
  change dot ((body x).plane (number (Pattern.label .Z))) _ <
      (body x).offset (number (Pattern.label .Z))
  rw [x.valid.signs.plane_eq,x.valid.signs.offset_eq,Raw.plane_dot,Raw.level]
  apply mul_lt_mul_of_pos_left _ (x.valid.signs.factor_pos _)
  rw [Zplane]
  change _ < ((-1/1000:ℚ):ℝ)
  norm_num
  linarith only [e,b.back h]

end Start
end
end Bloom.Plan.MeshCert

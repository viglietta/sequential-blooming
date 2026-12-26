import Blooming.CornerStartAxes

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

variable (x)

theorem Qplane : real ((raw x).normal (Pattern.label .Q)) = s x := rfl

theorem Iplane : real ((raw x).normal I) = p x := by
  change real (x.seed.cot • x.seed.S - x.seed.D - x.seed.taper • x.seed.R) = _
  rw [Angular.Fan.transport_sub,Angular.Fan.transport_sub,
    Angular.Fan.transport_smul,Angular.Fan.transport_smul,p,w,←sub_sub]
  rfl

theorem Zplane : real ((raw x).normal (Pattern.label .Z)) = z := by
  change real ((2,0,-15):PointQ) = z
  norm_num [real,z]

theorem Hplane : real ((raw x).normal Pattern.H) = H := by
  change real ((0,-1,0):PointQ) = H
  norm_num [real,H]

theorem axis :
    ((body x).hinge (idxQ x)).w = vector (dir (s x)) (dir (p x)) := by
  have t : (body x).tree.parent (idxQ x) = number I := by
    rw [x.valid.table.fixed,idxQ,tree_parent]; rfl
  change vector ((body x).plane (number (Pattern.label .Q)))
    ((body x).plane ((body x).tree.parent (idxQ x))) = _
  rw [t,x.valid.signs.plane_eq,x.valid.signs.plane_eq,Raw.plane,Raw.plane,Qplane,Iplane]

theorem onRaw {j : Face (N x)} {y : V} (h : (body x).onFace (number j) y) :
    dot (real ((raw x).normal j)) y = ((raw x).offset j:ℝ) := by
  have q := h.2
  rw [x.valid.signs.plane_eq,x.valid.signs.offset_eq,Raw.plane_dot,Raw.level] at q
  exact mul_left_cancel₀ (x.valid.signs.factor_pos j).ne' q

theorem panel (k : Nat) (e : k ≤ N x) :
    real ((raw x).normal (F k e)) = Angular.Fan.normal x.axes x.fan k := by
  change real ((x.seed.half (F k e)).1) = _
  rw [x.seed.panel_row]
  exact ((x.profile.window.fit x.profile.ordered).normal k e).1

theorem guardN :
    real ((raw x).normal W) = endNormal x.axes x.fan (tiny x) :=
  (Past.guard_eq x).1

theorem magQ : 0 < Spatial.sq (s x) := by rw [←Qplane];exact x.valid.signs.normal_pos _
theorem magI : 0 < Spatial.sq (p x) := by rw [←Iplane];exact x.valid.signs.normal_pos _

variable {x}
theorem Thin.axisU (h : Thin x) : ∃ t : ℝ, ((body x).hinge (idxQ x)).w = t • u x := by
  obtain ⟨t,_,_,e⟩ := Branch.axis (magQ x) (magI x) (lt_of_lt_of_le (by norm_num) h.tilt)
  exact ⟨t,(axis x).trans e⟩

theorem near_panel (x : Sample) (k : Nat) (e : k ≤ N x) :
    Near x (real ((raw x).normal (F k e))) := by
  rw [panel]
  refine (Angular.Fan.departure x.axes x.fan k).trans ?_
  have a : Mesh.sumTo x.fan.β k ≤ x.profile.ordered.frame.mass := x.fan.mass_mono e
  linarith only [a,x.profile.small.budget,x.profile.small.one]

theorem Thin.near_w (b : Thin x) : Near x (real ((raw x).normal W)) := by
  rw [guardN]
  unfold Near endNormal
  rw [add_sub_right_comm]
  apply (mag_add ..).trans
  have t : 0 < tiny x := x.profile.small.pos
  rw [mag_scale t]
  have b0 : x.profile.ordered.frame.mass ≤ tiny x / 4096 := x.profile.small.budget
  have e := Angular.Fan.departure x.axes x.fan (N x)
  change mag (Angular.Fan.normal x.axes x.fan (N x) - s x) ≤ 3*x.profile.ordered.frame.mass at e
  linarith only [e,b0,b.step,
    mul_le_mul_of_nonneg_left x.axes.radial t.le]

end Start
end
end Bloom.Plan.MeshCert

import Blooming.AngularSmallSeedProfile
import Blooming.PanelChart

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan Plan.EmitPlane Target
noncomputable section
variable {n : Nat} {b : Seed n} {f : Mesh.Frame n} {a : Axes} {δ : ℝ}

namespace Window
variable (w : Window b)

theorem ortho :
    dot w.axes.R w.axes.D = 0 ∧ dot w.axes.R w.axes.S = 0 ∧ dot w.axes.D w.axes.S = 0 := by
  have v (x y : PointQ) : real (Planes.wedge x y) = cross (real x) (real y) := by
    ext <;> simp [real,Planes.wedge,cross]
  have z (x y : V) : dot y (cross x y) = 0 ∧ dot (cross x y) x = 0 := by
    constructor <;> simp [cross,dot] <;> ring
  simp only [axes,Seed.R,Seed.D,Seed.S,Seed.S₀,transport_smul,v,dot_left,dot_right,
    (z _ _).1,(z _ _).2,dot_perp,mul_zero,and_self]

theorem oriented : 0 < dot w.axes.R (cross w.axes.D w.axes.S) := by
  change 0 < dot (real b.R) (cross (real b.D) (real b.S))
  rw [(base_form b).2.2.2.2.2]
  have u : 0 < baseSq b.u := by linarith only [w.base]
  have v : 0 < (b.rScale:ℝ) := by linarith only [w.r]
  have y : 0 < (b.dScale:ℝ) := by linarith only [w.d]
  have z : 0 < (b.sScale:ℝ) := by linarith only [w.s]
  positivity

theorem rpos : 0 < Spatial.sq w.axes.R := by
  change 0 < Spatial.sq (real b.R)
  linarith only [w.lengths.1]

theorem dpos : 0 < Spatial.sq w.axes.D := by
  change 0 < Spatial.sq (real b.D)
  linarith only [w.lengths.2.1]

def chart : Spatial.Chart where
  r := dir w.axes.R
  d := dir w.axes.D
  unitR := dir_unit w.rpos
  unitD := dir_unit w.dpos
  right := by rw [dir,dir,dot_left,dot_right,w.ortho.1,mul_zero,mul_zero]

theorem readR : w.chart.read w.axes.R = (mag w.axes.R,0,0) := by
  have m : w.axes.R = mag w.axes.R • w.chart.r := (reconstruct w.rpos).symm
  conv => lhs;arg 2;rw [m]
  rw [Chart.times]
  have h : w.chart.read w.chart.r = (1,0,0) := by
    rw [←w.chart.local_world (1,0,0)]
    simp [Chart.world]
  rw [h]
  simp

theorem readD : w.chart.read w.axes.D = (0,mag w.axes.D,0) := by
  have m : w.axes.D = mag w.axes.D • w.chart.d := (reconstruct w.dpos).symm
  conv => lhs;arg 2;rw [m]
  rw [Chart.times]
  have h : w.chart.read w.chart.d = (0,1,0) := by
    rw [←w.chart.local_world (0,1,0)]
    simp [Chart.world]
  rw [h]
  simp

theorem readS : w.chart.read w.axes.S = (0,0,mag w.axes.S) := by
  have y : 0 < dot w.chart.s w.axes.S := by
    change 0 < dot (cross (dir w.axes.R) (dir w.axes.D)) w.axes.S
    have m : dot (cross w.axes.R w.axes.D) w.axes.S =
        dot w.axes.R (cross w.axes.D w.axes.S) := by simp [dot,cross];ring
    rw [dir,dir,left_scale,cross_smul,dot_left,dot_left,m]
    exact mul_pos (one_div_pos.mpr (mag_pos w.rpos))
      (mul_pos (one_div_pos.mpr (mag_pos w.dpos)) w.oriented)
  have u : dot w.chart.r w.axes.S = 0 := by simp only [chart,dir,dot_left,w.ortho.2.1,mul_zero]
  have v : dot w.chart.d w.axes.S = 0 := by simp only [chart,dir,dot_left,w.ortho.2.2,mul_zero]
  have z := w.chart.world_local w.axes.S
  simp only [Chart.world,Chart.read,u,v,zero_smul,zero_add] at z
  have h := congrArg mag z
  rw [mag_scale y,mag_unit w.chart.unitS,mul_one] at h
  rw [Chart.read,u,v,h]

end Window
end
end Bloom.Angular.Fan

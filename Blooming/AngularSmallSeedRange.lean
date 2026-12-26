import Blooming.AngularSmallSeedWindow

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan Plan.EmitPlane Target
noncomputable section
variable {n : Nat} {b : Seed n} {f : Mesh.Frame n} {a : Axes} {δ : ℝ}

namespace Window
variable (w : Window b)
include w

def axes : Axes where
  R := real b.R
  D := real b.D
  S := real b.S
  radial := by nlinarith only [(w.lengths).1.2,mag_sq (real b.R)]
  depth := by nlinarith only [(w.lengths).2.1.2,mag_sq (real b.D)]
  base := by nlinarith only [(w.lengths).2.2.1,mag_sq (real b.S),mag_nn (real b.S)]

theorem sound : Sound w.axes := by
  refine ⟨?_,?_⟩
  · change mag (real b.S) ≤ _
    nlinarith only [(w.lengths).2.2.2,mag_sq (real b.S)]
  apply le_abs.mpr
  left
  change _ ≤ dot (real b.R) (cross (real b.D) (real b.S))
  rw [(base_form b).2.2.2.2.2]
  have y := between (by norm_num) (by norm_num) w.r w.d
  have z := between (by norm_num) (by norm_num) y w.s
  have h : 842805 * 77300000000 ≤ (842805:ℝ) * baseSq b.u ∧
      (842805:ℝ) * baseSq b.u ≤ 842805 * 77900000000 := by
    constructor <;> linarith only [w.base]
  have p := between (by norm_num) (by norm_num) z h
  linarith only [p]

theorem depth : 2300 ≤ component w.axes.D := by
  have y : 983047752000 * (636/1000) ≤ (983047752000:ℝ) * b.u ∧
      (983047752000:ℝ) * b.u ≤ 983047752000 * (637/1000) := by
    constructor <;> linarith only [w.u]
  have z := between (by norm_num) (by norm_num) w.d y
  change 2300 ≤ -(dot (real b.D) wall) / Spatial.sq (real b.D)
  apply (le_div_iff₀ (by linarith only [w.lengths.2.1.1])).mpr
  linarith only [z,w.lengths.2.1.2,(base_form b).2.2.2.1]

theorem height : 0 < component w.axes.S ∧ component w.axes.S ≤ 3800 := by
  have y : 2151293580 * (636/1000) - 349116642 ≤ (2151293580:ℝ) * b.u - 349116642 ∧
      (2151293580:ℝ) * b.u - 349116642 ≤ 2151293580 * (637/1000) - 349116642 := by
    constructor <;> linarith only [w.u]
  have z := between (by norm_num) (by norm_num) w.s y
  have p : 0 < Spatial.sq (real b.S) := by linarith only [w.lengths.2.2.1]
  change 0 < -(dot (real b.S) wall) / Spatial.sq (real b.S) ∧
    -(dot (real b.S) wall) / Spatial.sq (real b.S) ≤ 3800
  rw [lt_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith only [z,w.lengths.2.2.1,(base_form b).2.2.2.2.1]

theorem positive : 0 < component w.axes.D := by linarith only [w.depth]

theorem ratio : 0 < sideRatio w.axes ∧ sideRatio w.axes ≤ 2 := by
  unfold sideRatio
  exact ⟨div_pos w.height.1 w.positive,(div_le_iff₀ w.positive).mpr
    (by linarith only [w.depth,w.height.2])⟩

end Window
end
end Bloom.Angular.Fan

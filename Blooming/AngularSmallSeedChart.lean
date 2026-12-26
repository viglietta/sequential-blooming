import Blooming.AngularSmallSeedFine
import Blooming.AngularSmallSeedOrtho

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan Plan.EmitPlane Target
noncomputable section
variable {n : Nat} {b : Seed n} {f : Mesh.Frame n} {a : Axes} {δ : ℝ}

theorem Fine.depth (h : Fine b) (w : Window b) : component w.axes.D ≤ 2447 := by
  have y : 983047752000 * (636456/10^6) ≤ (983047752000:ℝ) * b.u ∧
      (983047752000:ℝ) * b.u ≤ 983047752000 * (636458/10^6) := by
    constructor <;> linarith only [h.u]
  have z := between (by norm_num) (by norm_num) h.d y
  change -(dot (real b.D) wall) / Spatial.sq (real b.D) ≤ 2447
  apply (div_le_iff₀ (by linarith only [h.lengths.2.1.1])).mpr
  linarith only [z,h.lengths.2.1.1,(base_form b).2.2.2.1]

theorem Fine.height (h : Fine b) (w : Window b) : 3661 ≤ component w.axes.S := by
  have y : 2151293580 * (636456/10^6) - 349116642 ≤ (2151293580:ℝ) * b.u - 349116642 ∧
      (2151293580:ℝ) * b.u - 349116642 ≤ 2151293580 * (636458/10^6) - 349116642 := by
    constructor <;> linarith only [h.u]
  have z := between (by norm_num) (by norm_num) h.s y
  change 3661 ≤ -(dot (real b.S) wall) / Spatial.sq (real b.S)
  apply (le_div_iff₀ (by linarith only [h.lengths.2.2.1])).mpr
  linarith only [z,h.lengths.2.2.2,(base_form b).2.2.2.2.1]

theorem Fine.bounds (h : Fine b) (w : Window b) :
    (999/1000 ≤ mag w.axes.R ∧ mag w.axes.R ≤ 1001/1000) ∧
    (999/1000 ≤ mag w.axes.D ∧ mag w.axes.D ≤ 1001/1000) ∧
    (999/1000 ≤ mag w.axes.S ∧ mag w.axes.S ≤ 1001/1000) ∧
    1493/1000 ≤ sideRatio w.axes := by
  have r {x : V} (k : 9999/10000 ≤ Spatial.sq x ∧ Spatial.sq x ≤ 10001/10000) :
      999/1000 ≤ mag x ∧ mag x ≤ 1001/1000 := by
    constructor <;> nlinarith only [mag_sq x,mag_nn x,k]
  refine ⟨r h.lengths.1,r h.lengths.2.1,r h.lengths.2.2,?_⟩
  exact (le_div_iff₀ w.positive).mpr (by linarith only [h.height w,h.depth w])

end
end Bloom.Angular.Fan

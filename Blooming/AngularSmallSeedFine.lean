import Blooming.AngularSmallSeedProfile

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan Plan.EmitPlane Target
noncomputable section
variable {n : Nat} {b : Seed n} {f : Mesh.Frame n} {a : Axes} {δ : ℝ}

structure Fine (b : Seed n) : Prop where
  u : (636456:ℝ)/10^6 ≤ b.u ∧ (b.u:ℝ) ≤ 636458/10^6
  r : (108927:ℝ)/10^8 ≤ b.rScale ∧ (b.rScale:ℝ) ≤ 108928/10^8
  d : (391029:ℝ)/10^14 ≤ b.dScale ∧ (b.dScale:ℝ) ≤ 391030/10^14
  s : (358981:ℝ)/10^11 ≤ b.sScale ∧ (b.sScale:ℝ) ≤ 358983/10^11

theorem Fine.window (h : Fine b) : Window b := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h.u,h.r,h.d,h.s]

theorem Fine.base (w : Fine b) :
    77598000000 ≤ baseSq b.u ∧ baseSq b.u ≤ 77600000000 := by
  have x := pow_le_pow_left₀ (by norm_num) w.u.1 2
  have y := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 636456/10^6).trans w.u.1) w.u.2 2
  unfold baseSq
  constructor <;> linarith only [x,y,w.u]

theorem Fine.lengths (w : Fine b) :
    (9999/10000 ≤ Spatial.sq (real b.R) ∧ Spatial.sq (real b.R) ≤ 10001/10000) ∧
    (9999/10000 ≤ Spatial.sq (real b.D) ∧ Spatial.sq (real b.D) ≤ 10001/10000) ∧
    (9999/10000 ≤ Spatial.sq (real b.S) ∧ Spatial.sq (real b.S) ≤ 10001/10000) := by
  obtain ⟨x,y,z,_⟩ := base_form b
  rw [x,y,z]
  have h : 842805 * 77598000000 ≤ (842805:ℝ) * baseSq b.u ∧
      (842805:ℝ) * baseSq b.u ≤ 842805 * 77600000000 := by
    constructor <;> linarith only [w.base]
  have m := between (by norm_num) (by norm_num) (squared (by norm_num) w.d) h
  have k := between (by norm_num) (by norm_num) (squared (by norm_num) w.s) w.base
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [m,k,squared (by norm_num) w.r]

end
end Bloom.Angular.Fan

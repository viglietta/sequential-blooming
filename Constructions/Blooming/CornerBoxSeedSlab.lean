import Blooming.CornerBoxSeedSpan

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane
open Angular.Fan (Window Profile)
open Mesh.Frame (Point)
variable {n : Nat} {b : Seed n}

namespace Probe

structure Slab (p : V) : Prop where
  radial : ∃ x : ℝ, 84/100 ≤ x ∧ x ≤ 92/100 ∧
    162*x-6 ≤ p.1 ∧ p.1 ≤ 162*x ∧ 81*x-7 ≤ p.2.1 ∧ p.2.1 ≤ 81*x+1 ∧
    900*x ≤ p.2.2 ∧ p.2.2 ≤ 900*x+2
  thin : 2*p.2.1 - p.1 ≤ 1
  wall : -1215*p.1+4230*p.2.1-162*p.2.2 ≤ 11

set_option maxHeartbeats 1400000

theorem slab {u x y z : ℝ}
    (hu : 636/1000 ≤ u ∧ u ≤ 637/1000) (hx : 84/100 ≤ x ∧ x ≤ 92/100)
    (hy : 0 ≤ y ∧ y ≤ 33/10^9) (hz : -1/10^8 ≤ z ∧ z ≤ 0) :
    Slab (span u x y z) := by
  have d := mul_le_mul_of_nonneg_left hu.1 hy.1
  have e := mul_le_mul_of_nonneg_left hu.2 hy.1
  have s := mul_le_mul_of_nonpos_left hu.1 hz.2
  have t := mul_le_mul_of_nonpos_left hu.2 hz.2
  refine ⟨⟨x,hx.1,hx.2,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    norm_num [span,R,D,S,EmitPlane.Support.fixedE,real,cross] <;>
    linarith only [d,e,s,t,hy,hz]

theorem near (w : Window b) {r d h : ℝ} (hr : r ∈ [788,831]) (hd : d ∈ [0,8])
    (hh : h ∈ [-(9/4096),0]) : Slab (lift w.axes ⟨r,d,h⟩) := by
  have br : 788 ≤ r ∧ r ≤ 831 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> norm_num
  have bd : 0 ≤ d ∧ d ≤ 8 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> norm_num
  have bh : -(9/4096) ≤ h ∧ h ≤ 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl <;> norm_num
  rw [span_eq w]
  apply slab w.u
  · have x : 0 < (b.rScale:ℝ) := by linarith only [w.r]
    change 84/100 ≤ r / Spatial.sq (real b.R) * b.rScale ∧
      r / Spatial.sq (real b.R) * b.rScale ≤ 92/100
    rw [(Angular.Fan.base_form b).1,show r/((b.rScale:ℝ)^2*842805)*b.rScale =
      r/(b.rScale*842805) by field_simp]
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [br,w.r]),
      (div_le_iff₀ (by positivity)).mpr (by linarith only [br,w.r])⟩
  · have x : 0 < (b.dScale:ℝ) := by linarith only [w.d]
    have m : 0 < Spatial.sq (real b.D) := w.dpos
    change 0 ≤ d/Spatial.sq (real b.D) * b.dScale ∧
      d/Spatial.sq (real b.D) * b.dScale ≤ 33/10^9
    rw [div_mul_eq_mul_div]
    refine ⟨div_nonneg (mul_nonneg bd.1 x.le) m.le,(div_le_iff₀ m).mpr ?_⟩
    linarith only [w.lengths.2.1,Angular.Fan.between le_rfl (by norm_num) bd w.d]
  · have x : 0 < (b.sScale:ℝ) := by linarith only [w.s]
    have m : 0 < Spatial.sq (real b.S) := by linarith only [w.lengths.2.2]
    change -1/10^8 ≤ h/Spatial.sq (real b.S) * b.sScale ∧
      h/Spatial.sq (real b.S) * b.sScale ≤ 0
    rw [div_mul_eq_mul_div]
    refine ⟨(le_div_iff₀ m).mpr ?_,div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg bh.2 x.le) m.le⟩
    linarith only [w.lengths.2.2,mul_le_mul_of_nonneg_right bh.1 x.le,w.s]

end Probe
end
end Bloom.Plan.MeshCert

import Blooming.CornerLegacyGuard

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane Filter Topology
open Cert.Ref (bounds plane Plane node O base)
open Cert.Ref.Panel (relative U pt eval)
open Cert (realRoot)
open Realize (arm tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Past

open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (transport_add transport_smul transport_sub)
variable {k : Fin 30}

open Angular.Fan (component between wall base_form Window)

theorem width {n : Nat} {b : Seed n} (w : Window b) :
    1 ≤ Angular.Fan.sideRatio w.axes := by
  have d : component w.axes.D ≤ 3000 := by
    have y : 983047752000 * (636/1000) ≤ (983047752000:ℝ) * b.u ∧
        (983047752000:ℝ) * b.u ≤ 983047752000 * (637/1000) := by
      constructor <;> linarith only [w.u]
    have z := between (by norm_num) (by norm_num) w.d y
    change -(dot (real b.D) wall) / Spatial.sq (real b.D) ≤ _
    apply (div_le_iff₀ (by linarith only [w.lengths.2.1.1])).mpr
    linarith only [z,w.lengths.2.1.1,(base_form b).2.2.2.1]
  have s : 3000 ≤ component w.axes.S := by
    have y : 2151293580 * (636/1000) - 349116642 ≤ (2151293580:ℝ) * b.u - 349116642 ∧
        (2151293580:ℝ) * b.u - 349116642 ≤ 2151293580 * (637/1000) - 349116642 := by
      constructor <;> linarith only [w.u]
    have z := between (by norm_num) (by norm_num) w.s y
    change 3000 ≤ -(dot (real b.S) wall) / Spatial.sq (real b.S)
    apply (le_div_iff₀ (by linarith only [w.lengths.2.2.1])).mpr
    linarith only [z,w.lengths.2.2.2,(base_form b).2.2.2.2.1]
  exact (one_le_div w.positive).mpr (d.trans s)

def shrink (x : Sample) := (x.seed.taper:ℝ)/(x.slope + x.seed.cot)

theorem enough (x : Sample) : 1 ≤ x.slope + x.seed.cot :=
  (width x.profile.window).trans (le_add_of_nonneg_right (by exact_mod_cast x.profile.cot))

theorem key (x : Sample) :
    dot (x.axes.S - shrink x • x.axes.R) (x.ptAt 15) = -750 * shrink x := by
  have q := x.incident 15 (i:=I) (by simp [core,Pattern.fixed,corners])
  change dot (real (x.seed.cot • x.seed.S - x.seed.D - x.seed.taper • x.seed.R)) _ =
    ((-750*x.seed.taper:ℚ):ℝ) at q
  simp only [transport_sub,transport_smul,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat] at q
  change dot ((x.seed.cot:ℝ) • x.axes.S - x.axes.D - (x.seed.taper:ℝ) • x.axes.R)
    (x.ptAt 15) = _ at q
  rw [dot_swap,dot_minus,dot_minus,dot_right,dot_right,dot_swap _ x.axes.D,
    dot_swap _ x.axes.S,dot_swap _ x.axes.R] at q
  have r := x.incident 15 (i:=Pattern.label .C) (by simp [core,Pattern.fixed,corners])
  have a := (x.profile.localCert .side (x.ptAt 15)).transfer.2.1.mp (sub_eq_zero.mpr r.symm)
  change dot x.axes.D (x.ptAt 15) + x.slope * dot x.axes.S (x.ptAt 15) = 0 at a
  rw [dot_swap,dot_minus,dot_right,dot_swap _ x.axes.S,dot_swap _ x.axes.R,shrink]
  have b : 0 < x.slope + x.seed.cot := lt_of_lt_of_le zero_lt_one (enough x)
  field_simp
  linarith only [q,a]

theorem Limits.I15 (s : Limits ℱ X v) : Carries ℱ X v 15 (plane .c) := by
  have q : Tendsto (fun i => shrink (X i)) ℱ (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s.taper ?_ ?_
    · exact fun i => div_nonneg (by exact_mod_cast (X i).profile.pos.le)
        (le_trans zero_le_one (enough (X i)))
    · exact fun i => div_le_self (by exact_mod_cast (X i).profile.pos.le) (enough (X i))
  have m := s.align.height.sub (q.smul s.align.radial)
  have b := q.const_mul (-750)
  rw [zero_smul,sub_zero] at m
  rw [mul_zero] at b
  exact liftQ ⟨_,m,b.congr' (Eventually.of_forall fun i => (key (X i)).symm)⟩

end Past
end
end Bloom.Plan.MeshCert

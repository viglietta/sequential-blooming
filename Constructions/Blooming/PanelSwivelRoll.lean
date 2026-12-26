import Blooming.PanelSwivelRate
import Blooming.PanelSwivelFast
import Blooming.AngularSmallSensePose
import Blooming.EmitPlaneDisplacement
namespace Bloom.Plan.MeshCert.Accuracy.Swivel
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
open Target Pattern
open Cert.Ref.Panel (pt U)
open Reference (truth)
open Trace (Flag)
open Finish.Chain
open Angular.Sense.Local (dim)
variable {x : Sample}

open Realize (mag_nn mag_sub mag_add)
theorem magTurn (a : ℝ) (x : V) : mag (turn pole a x) = mag x := by
  rw [mag,Spatial.norm (cayley ..)];rfl

theorem small_comp {z : V} {b : ℝ} (h : mag z ≤ b) :
    |z.1| ≤ b ∧ |z.2.1| ≤ b ∧ |z.2.2| ≤ b := by
  have s := Realize.dist_le_mag z 0
  rw [sub_zero] at s
  change max (dist z.1 0) (max (dist z.2.1 0) (dist z.2.2 0)) ≤ _ at s
  simpa only [max_le_iff,Real.dist_eq,sub_zero] using s.trans h

theorem magClose {p : α → V}
    (h : Close ℱ (precision X) p (fun _ => 0) 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in ℱ, mag (p i) ≤ K * precision X i := by
  obtain ⟨a,u,e⟩ := h.x.bound
  obtain ⟨b,v,f⟩ := h.y.bound
  obtain ⟨d,w,l⟩ := h.z.bound
  refine ⟨a+b+d+1,by positivity,?_⟩
  filter_upwards [e,f,l] with i m n r
  have t : 0 ≤ precision X i := by unfold precision;positivity
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,abs_of_nonneg t] at m n r
  have bound (x : V) : mag x ≤ |x.1|+|x.2.1|+|x.2.2| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    unfold Spatial.sq dot
    nlinarith only [sq_abs x.1,sq_abs x.2.1,sq_abs x.2.2,
      mul_nonneg (abs_nonneg x.1) (abs_nonneg x.2.1),
      mul_nonneg (abs_nonneg x.1) (abs_nonneg x.2.2),
      mul_nonneg (abs_nonneg x.2.1) (abs_nonneg x.2.2)]
  exact (bound _).trans (by linarith only [m,n,r,t])

theorem stack (a b : ℝ) (n : 1-a*b ≠ 0) (p : V) :
    turn pole b (turn pole a p) = turn pole ((a+b)/(1-a*b)) p := by
  simpa only [neg_neg,mul_neg,sub_neg_eq_add,← sub_eq_add_neg] using
    (compose unit p a (-b) (by rw [mul_neg,←sub_eq_add_neg];exact n)).symm

theorem commute (a b : ℝ) (n : 1-a*b ≠ 0) (p : V) :
    turn pole b (turn pole a p) = turn pole a (turn pole b p) := by
  rw [stack a b n,stack b a (by rwa [mul_comm]),add_comm a b,mul_comm a b]

theorem tilt (z : V) (a : ℝ) (p : V) :
    Release.twist z a p = turn pole a p + (z - turn pole a z) := by
  rw [Release.twist,←turn_diff]
  abel

theorem twist_mag (z : V) (a : ℝ) (p : V) :
    mag (Release.twist z a p) ≤ mag p + 2*mag z := by
  rw [tilt]
  apply (mag_add _ _).trans
  have m := mag_sub z (turn pole a z)
  rw [magTurn] at m
  rw [magTurn]
  linarith only [m]

theorem swap_twist (z y : V) (a b : ℝ) (n : 1-a*b ≠ 0) (p : V) :
    Release.twist y b (Release.twist z a p) = Release.twist (Release.twist y b z) a (Release.twist y b p) := by
  have k : Release.twist y b p - Release.twist y b z = turn pole b (p-z) := by
    rw [Release.twist,Release.twist,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right]
  conv => rhs; rw [Release.twist,k,← commute a b n]
  conv => lhs; rw [Release.twist,Release.twist,add_sub_right_comm,turn_plus]
  rw [Release.twist,add_assoc]

theorem compose_twist (z : V) (a b : ℝ) (n : 1-a*b ≠ 0) (p : V) :
    Release.twist z b (Release.twist z a p) = Release.twist z ((a+b)/(1-a*b)) p := by
  rw [Release.twist,Release.twist,add_sub_cancel_left,stack a b n];rfl

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

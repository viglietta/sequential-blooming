import Blooming.PanelSwivelTime
import Blooming.PanelSwivelControl
import Blooming.AngularSmallSenseLaunch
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

open Set
variable {a b d : ℝ}

def dial (a b d : ℝ) := phase (advance a d / b)

theorem dial_val (p : 0 < b) (u : 0 ≤ advance a d ∧ advance a d ≤ b) :
    (dial a b d).val * b = advance a d := by
  have z : advance a d / b ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg u.1 p.le,(div_le_one p).mpr u.2⟩
  rw [dial,phase_val z,div_mul_cancel₀ _ p.ne']

theorem dial_cont {f : ℝ → ℝ} (a b : ℝ) (c : Continuous f)
    (m : ∀ x, 1-a*f x ≠ 0) : Continuous (fun x => (dial a b (f x)).val) :=
  phase_cont.comp (((continuous_const.add c).div
    (continuous_const.sub (continuous_const.mul c)) m).div_const b)

@[simp] theorem flat (a : ℝ) : advance a 0 = a := by simp [advance]
@[simp] theorem zero (a : ℝ) : advance 0 a = a := by simp [advance]

theorem advance_up (p : 0 ≤ d) (q : 0 ≤ a) (n : 0 < 1-a*d) :
    a ≤ advance a d := by
  apply (le_div_iff₀ n).mpr
  linarith only [p,mul_nonneg (mul_nonneg q q) p]

theorem advance_mono {e : ℝ} (l : d ≤ e) (n : 0 < 1-a*d) (m : 0 < 1-a*e) :
    advance a d ≤ advance a e := by
  apply (div_le_div_iff₀ n m).mpr
  linarith only [l,mul_le_mul_of_nonneg_left l (sq_nonneg a)]

theorem aligned_val {b r : ℝ} (t : 3/100 ≤ b ∧ b ≤ 1/20)
    (h : 0 ≤ r ∧ r ≤ 1/1000) :
    advance r (advance b (-r)) = b := by
  rw [show advance r (advance b (-r)) = advance (advance b (-r)) r by
    unfold advance; rw [add_comm r,mul_comm r]]
  exact (back t h).2.2

open Realize (mag_nn mag_add mag_sub)
theorem discrepancy {y z k : V} {a b u : ℝ} (n : 1-a*b ≠ 0)
    (v : advance a b = u) :
    ∃ m : V, mag m ≤ 2*(mag y + mag z + mag k) ∧
      ∀ p, Release.twist z b (Release.twist y a p) = Release.twist k u p + m := by
  let d := fun (z : V) (t : ℝ) => z - turn pole t z
  have e (z : V) (t : ℝ) : mag (d z t) ≤ 2*mag z := by
    have w := mag_sub z (turn pole t z)
    rw [magTurn] at w
    unfold d
    linarith only [w]
  refine ⟨turn pole b (d y a) + d z b - d k u,?_,?_⟩
  · apply (mag_sub _ _).trans
    apply (add_le_add (mag_add _ _) (e k u)).trans
    rw [magTurn]
    linarith only [e y a,e z b]
  intro p
  rw [tilt,tilt,tilt,turn_plus,stack _ _ n]
  unfold advance at v
  rw [v]
  unfold d
  abel

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

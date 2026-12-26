import Blooming.PanelSwivelRate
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

open Angular.Sense (mark)
def advance (a d : ℝ) := (a+d)/(1-a*d)

theorem forward {a b d : ℝ} (_la : 0 ≤ a) (_e : a ≤ b)
    (n : 0 < 1-a*d) (u : 0 ≤ a+d) (v : d*(1+a*b) ≤ b-a) :
    0 ≤ advance a d ∧ advance a d ≤ b :=
  ⟨div_nonneg u n.le,(div_le_iff₀ n).mpr (by linarith only [v])⟩

theorem den {a b : ℝ} (p : |a| ≤ 1/2) (q : |b| ≤ 1/2) : 0 < 1-a*b := by
  have u := mul_le_mul p q (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at u
  linarith only [(abs_le.mp u).2]

theorem back {u r : ℝ} (hu : 3/100 ≤ u ∧ u ≤ 1/20)
    (hr : 0 ≤ r ∧ r ≤ 1/1000) :
    1/50 ≤ advance u (-r) ∧ advance u (-r) ≤ u ∧
    advance (advance u (-r)) r = u := by
  have a : 0 < 1-u*(-r) := den (by rw [abs_le]; constructor <;> linarith only [hu])
    (by rw [abs_le]; constructor <;> linarith only [hr])
  have s := mul_nonneg (show 0 ≤ u by linarith only [hu]) hr.1
  have t := mul_le_mul hu.2 hr.2 hr.1 (by norm_num)
  have v : 1/50 ≤ advance u (-r) := (le_div_iff₀ a).mpr (by linarith only [hu,hr,s,t])
  have w : advance u (-r) ≤ u := (div_le_iff₀ a).mpr (by
    linarith only [hr,mul_nonneg (sq_nonneg u) hr.1])
  have k := den (a:=advance u (-r)) (b:=r)
    (by rw [abs_le];constructor <;> linarith only [v,w,hu])
    (by rw [abs_le];constructor <;> linarith only [hr])
  refine ⟨v,w,(div_eq_iff k.ne').mpr ?_⟩
  unfold advance
  have p : 0 < 1+u*r := by linarith only [s]
  rw [mul_neg,sub_neg_eq_add]
  field_simp
  ring

theorem advance_prior {a b d : ℝ} (la : 1/50 ≤ a) (_ha : a ≤ 1/20) (top : a ≤ b)
    (hp : 0 ≤ d) (hd : d ≤ 1/1000) :
    0 ≤ advance a (-d) ∧ advance a (-d) ≤ b := by
  have z : 0 ≤ a := by linarith
  refine forward z top (by rw [mul_neg];linarith only [mul_nonneg z hp])
    (by linarith only [la,hd]) ?_
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp)
    (add_nonneg zero_le_one (mul_nonneg z (z.trans top)))) (sub_nonneg.mpr top)

theorem advance_after {a b d : ℝ} (la : 0 ≤ a) (ha : a ≤ 1/20)
    (hp : 0 ≤ d) (hd : d ≤ 1/1000)
    (slack : 1 ≤ b ∨ (b ≤ 1/20 ∧ d*(1005/1000) < b-a) ∨ (a=0 ∧ d ≤ b)) :
    0 ≤ advance a d ∧ advance a d ≤ b := by
  have n := den (a:=a) (b:=d)
    (by rw [abs_le];constructor <;> linarith) (by rw [abs_le];constructor <;> linarith)
  rcases slack with q|⟨q,w⟩|⟨rfl,w⟩
  · refine ⟨div_nonneg (by positivity) n.le, le_trans ((div_le_iff₀ n).mpr ?_) q⟩
    linarith only [ha,hd,mul_le_mul ha hd hp (by norm_num)]
  · refine forward la (by linarith only [w,hp]) n (by positivity) ?_
    have l := mul_le_mul_of_nonneg_left q la
    linarith only [w,mul_le_mul_of_nonneg_left (show 1+a*b ≤ 1005/1000 by
      linarith only [l,ha]) hp]
  simpa only [advance,zero_mul,zero_add,sub_zero,div_one] using And.intro hp w

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

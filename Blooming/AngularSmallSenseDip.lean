import Blooming.AngularSmallSenseLaunch
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

namespace Dock

def bend (a b : ℝ) := b / (a + Real.sqrt (a^2+b^2))

private theorem quotient (a b u : ℝ) (h : 0 < u) (p : u^2 = 2*a*u+b^2) :
    2 * (b / u) / (1+(b/u)^2) * b - 2 * (b/u)^2 / (1+(b/u)^2) * a = b^2/u := by
  have d : u^2+b^2 ≠ 0 := by positivity
  field_simp
  linear_combination b^2*p

theorem depression {a b : ℝ} (h : 0 < a) :
    let t := bend a (max 0 b)
    2*t/(1+t^2)*b - 2*t^2/(1+t^2)*a = drop a (max 0 b) := by
  by_cases e : 0 ≤ b
  · rw [max_eq_right e]
    refine quotient _ _ _ (by positivity) ?_
    linarith only [Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)]
  simp [max_eq_left (le_of_not_ge e),bend,drop]

def accelAt (F n p : V) := dot n p - dot F n * dot F p
def rateAt (F n p : V) := -dot (cross F n) p

theorem at_bend {F n p : V} (u : Spatial.sq F = 1) (h : 0 < accelAt F n p) :
    let t := bend (accelAt F n p) (max 0 (rateAt F n p))
    dot (turn F (-t) n) p =
      dot n p + drop (accelAt F n p) (max 0 (rateAt F n p)) := by
  let t := bend (accelAt F n p) (max 0 (rateAt F n p))
  have m := depression (b:=rateAt F n p) h
  change 2*t/(1+t^2)*_ - 2*t^2/(1+t^2)*_ = _ at m
  change dot (turn F (-t) n) p = _
  rw [turn,cross_sq,u,one_smul,denom,u,mul_one,neg_sq,dot_swap,dot_plus,dot_plus,
    dot_right,dot_right,dot_minus,dot_right,dot_swap p F,dot_swap p n,dot_swap p (cross F n)]
  rw [←m]
  unfold rateAt accelAt
  ring

theorem bend_range {a b u : ℝ} (i : 1 ≤ a) (j : 0 ≤ b) (k : b ≤ 100*u) :
    0 ≤ bend a b ∧ bend a b ≤ 100*u := by
  unfold bend
  have p : 1 ≤ a + Real.sqrt (a^2+b^2) :=
    i.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  exact ⟨div_nonneg j (zero_le_one.trans p),(div_le_self j p).trans k⟩

end Dock
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.AngularSmallStrip

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan
noncomputable section
variable {n : Nat} {r : Raw n} {f : Mesh.Frame n} {κ : ℝ}

open Scale MachineGraph Logic
variable {a : Axes} {B c t δ : ℝ}

theorem weighted (s : r.Signs) (e : Matches a r f (kappa t))
    (u : f.Small δ (kappa t)) (z : Small B c t) (i : Fin n)
    {w : ℝ} (cap : w ≤ B) :
    w * (AngleFraction.tangent (s.body.hinge (idx (.inr i))))^2 ≤ 9/1048576 := by
  have m := u.budget.trans (div_le_div_of_nonneg_right u.one (by norm_num))
  have b : mag (s.body.hinge (idx (.inr i))).w ≤ (12/4096)*t := by
    have g : kappa t ≤ t := by
      simpa only [pow_one,kappa] using pow_le_pow_of_le_one z.pos.le (z.tiny.trans z.unit)
        (by decide : 1 ≤ 3)
    linarith only [ordinary s e m i,(beta f i).trans u.budget,g]
  change w * (mag (s.body.hinge (idx (.inr i))).w)^2 ≤ _
  calc
    _ ≤ B*((12/4096)*t)^2 := mul_le_mul cap
      (pow_le_pow_left₀ (mag_nn _) b 2) (sq_nonneg _) z.budget.le
    _ = 9/1048576 * nu B t := by unfold nu; ring
    _ ≤ _ := mul_le_of_le_one_right (by norm_num)
      (z.nu_limit.trans (pow_le_one₀ z.positive.le z.unit))

variable {m : Nat} {A : Type} [DecidableEq A] {v : Test m A}
    {x : Word m} {i : A} {p : A → Bool}

theorem selector {r : Raw (N v)} {f : Mesh.Frame (N v)}
    (s : r.Signs) (e : Matches a r f (kappa t)) (u : f.Small δ (kappa t))
    (z : Small (scaleBudget v) c t) (b : Bounds v) (prep : Spare.Prepared v x i p) :
    (Spare.weight v i : ℝ) * (AngleFraction.selectorTangent v s.body)^2 ≤ 9/1048576 := by
  obtain ⟨_,_,_,q⟩ := prep.inputs b
  have bound : (Spare.weight v i : ℝ) ≤ scaleBudget v := by
    have g := (ranges v).2.2.2.2
    linarith
  exact weighted s e u z (slotNum v .z) bound

open Compact Compact.Emit

theorem small (d : Fixed) {r : Raw (N (register d))} {f : Mesh.Frame (N (register d))}
    (s : r.Signs) (e : Matches a r f (kappa t)) (u : f.Small δ (kappa t))
    (z : Small (scaleBudget (register d)) c t) :
    (Spare.weight (register d) (spare d.m d.G.length) : ℝ) *
      (AngleFraction.selectorTangent (register d) s.body)^2 ≤ 1/4 :=
  (selector s e u z (rules d).bounds (ready d)).trans (by norm_num)

theorem envelope (d : Fixed) {r : Raw (N (register d))}
    {g : Envelope.Fan (N (register d))} (s : r.Signs)
    (e : Matches a r (Mesh.frame g) (kappa t)) (z : Small (scaleBudget (register d)) c t)
    (tiny : c ≤ 1/4096) (mass : Mesh.sumTo g.coeff (N (register d)) ≤ sigma (weightTotal (register d)) t) :
    (Spare.weight (register d) (spare d.m d.G.length) : ℝ) *
      (AngleFraction.selectorTangent (register d) s.body)^2 ≤ 1/4 :=
  small d s e (Mesh.from_test _ _ (a:=1) (by norm_num) (by norm_num) z tiny mass) z

end
end Bloom.Angular.Fan

import Blooming.PanelLateral
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Scale Spatial Spatial.Panel
variable {c : ℚ} {v : Fixed} {L : ℝ}

private theorem total_le {I : Type} (l : List I) {f g : I → ℝ}
    (e : ∀ i, |f i| ≤ g i * 11000) :
    |total l f| ≤ total l g * 11000 := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (e i) ih)

theorem response_le (h : Fine c L) {f : Fin (size v) → ℝ} (a : Bounded v f)
    {r d : ℝ} (hr : |r| ≤ 5000) (hd : |d| ≤ 5000) :
    |response c v (panel c v) f r d| ≤ travel c v * 11000 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (mass h v) (by norm_num))
  apply total_le
  intro i
  have g := Forge.output_profile h.pos h.limit v
  let e := Forge.row c v i
  have m : 0 < (e.mass:ℝ) := g.ordered.mass i
  have j : |(e.slope:ℝ)| ≤ 1 := by
    have t : 16/100 < (e.slope:ℝ) ∧ (e.slope:ℝ) < 17/100 := g.ordered.slope i
    rw [abs_le]
    constructor <;> linarith only [t]
  have w : 788 < (e.start:ℝ) ∧ (e.start:ℝ) < 792 := g.ordered.origin i
  have z : |r - e.start| ≤ 6000 := by
    rw [abs_le];constructor <;> linarith only [abs_le.mp hr,w]
  change |jump e r d * f i| ≤ (e.mass:ℝ) * 11000
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (a i)).trans
  rw [jump,abs_mul,abs_of_pos m]
  apply mul_le_mul_of_nonneg_left _ m.le
  apply (abs_sub ..).trans
  rw [Fan.breakAt,abs_mul,show (11000:ℝ) = 5000+6000 by norm_num]
  exact add_le_add hd ((mul_le_of_le_one_right (abs_nonneg _) j).trans z)

theorem tip_size (h : Fine c L) (big : 2000000000 ≤ L) (v : Fixed) :
    20000000 * (τ c v)^6 ≤ travel c v := by
  have u : eps (τ c v) ≤ travel c v :=
    le_mul_of_one_le_left (rates h.pos v).positive.le (h.tiny v).big
  exact (h.sensor v big).trans (by linarith only [h.tight v,u,h.travel_pos v])

end
end Bloom.Angular.Sense

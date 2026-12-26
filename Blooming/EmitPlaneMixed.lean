import Blooming.EmitPlaneRules
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

variable {d : Data} {s : Table} (b : Laws d s) (L : List Key)
include b
set_option maxHeartbeats 1000000
theorem one : Allow L s (some .R) (normal d s L (some .R)) := by
  intro f z
  have hr := b.p.trans b.order
  have lp := sub_pos.mpr (b.order.trans b.r)
  have lr := sub_pos.mpr b.r
  have diff := sub_pos.mpr b.order
  have u := b.η
  have m := fun h => show f (s (some .P)) = 0 from z _ h (by decide)
  have P (h : some .P ∈ L) := m h
  have e (h : none ∈ L) := z _ h (by decide)
  have c (h : some .C ∈ L) := z _ h (by decide)
  unfold normal
  rw [pick]
  by_cases h : none ∈ L
  · rw [ite_eq_left h]
    have x := e h
    by_cases j : some .C ∈ L
    · rw [ite_eq_left j]
      refine ⟨d.η*d.r*(1-d.r),by positivity,?_⟩
      simp [modified,b.R,mix,x,c j]
    rw [ite_eq_right j]
    by_cases k : some .P ∈ L
    · rw [ite_eq_left k]
      refine ⟨d.η*d.r*(d.r-d.p),by positivity,?_⟩
      have q := P k
      simp only [b.P,b.R,mix,map_sub,map_add,map_smul,smul_eq_mul,x,modified] at q ⊢
      apply mul_left_cancel₀ b.p.ne'
      linear_combination d.r*q
    rw [ite_eq_right k]
    refine ⟨d.r,hr,?_⟩
    simp [modified,b.R,mix,x]
    ring
  rw [ite_eq_right h]
  by_cases j : some .C ∈ L
  · rw [ite_eq_left j]
    have y := c j
    by_cases k : some .P ∈ L
    · rw [ite_eq_left k]
      refine ⟨d.η*(1-d.r)*(d.r-d.p),by positivity,?_⟩
      have q := P k
      simp only [b.P,b.R,mix,map_sub,map_add,map_smul,smul_eq_mul,y,modified,map_neg] at q ⊢
      apply mul_left_cancel₀ lp.ne'
      linear_combination (1-d.r)*q
    rw [ite_eq_right k]
    refine ⟨1-d.r,lr,?_⟩
    simp [modified,b.R,mix,y]
    ring
  rw [ite_eq_right j]
  by_cases k : some .P ∈ L
  · rw [ite_eq_left k]
    refine ⟨d.r-d.p,diff,?_⟩
    have q := P k
    simp only [b.P,b.R,mix,map_sub,map_add,map_smul,smul_eq_mul,modified] at q ⊢
    linear_combination q
  rw [ite_eq_right k]
  exact same _

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

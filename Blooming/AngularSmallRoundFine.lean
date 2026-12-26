import Blooming.AngularSmallRound
import Blooming.Root

namespace Bloom.Angular.Fan.Round
open Plan.EmitPlane Spatial Search.Binary.Gen Complexity
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {n : Nat} {b : Seed n} {X : Type} {w : X → Word} {u : X → ℚ} {k : X → Nat}

def Near (u : ℝ) := 63645708/10^8 ≤ u ∧ u ≤ 63645712/10^8

open Cert Cert.Ref

theorem near {x : Tangent.Point} (h : x ∈ Tangent.region)
    {v : ℝ} (e : |v - x .u| ≤ 1/10^8) : Near v := by
  have u : Brackets bounds x := h
  have g := u Param.u
  norm_num [bounds,centerTick,Box.Holds,Cert.grid] at g
  rw [abs_le] at e
  unfold Near
  constructor <;> linarith only [g,e]

theorem sqBase {u : ℝ} (h : Near u) :
    77598650000 ≤ baseSq u ∧ baseSq u ≤ 77598750000 := by
  have x := pow_le_pow_left₀ (by norm_num) h.1 2
  have y := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 63645708/10^8).trans h.1) h.2 2
  unfold baseSq
  constructor <;> linarith only [x,y,h.1,h.2]

theorem fine {p : Nat} (c : 60 ≤ p) (h : Near b.u) : Fine (normalize b p) := by
  have s : 77598650000 ≤ (base b.u : ℝ) ∧ (base b.u:ℝ) ≤ 77598750000 := by
    rw [base_real];exact sqBase h
  have d : 842805 * 77598650000 ≤ ((842805 * base b.u : ℚ):ℝ) ∧
      ((842805 * base b.u : ℚ):ℝ) ≤ 842805 * 77598750000 := by
    push_cast
    constructor <;> linarith only [s]
  have r : 842805 ≤ ((842805:ℚ):ℝ) ∧ ((842805:ℚ):ℝ) ≤ 842805 := by norm_num
  refine ⟨?_,interval c r ?_ ?_ ?_ ?_,interval c d ?_ ?_ ?_ ?_,interval c s ?_ ?_ ?_ ?_⟩
  · change (636456:ℝ)/10^6 ≤ b.u ∧ (b.u:ℝ) ≤ 636458/10^6
    constructor <;> linarith only [h.1,h.2]
  all_goals norm_num

theorem cScale (b : Seed n) {p : Nat} (c : 60 ≤ p) :
    22706/10^8 ≤ ((normalize b p).cScale:ℝ) ∧ ((normalize b p).cScale:ℝ) ≤ 22707/10^8 := by
  have r : 19395369 ≤ ((19395369:ℚ):ℝ) ∧ ((19395369:ℚ):ℝ) ≤ 19395369 := by norm_num
  apply interval c r <;> norm_num

end
end Bloom.Angular.Fan.Round

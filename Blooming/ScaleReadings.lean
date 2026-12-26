import Blooming.ScaleBudget
import Bloom.LogicRead

namespace Bloom.Scale
noncomputable section
open Logic MachineGraph
variable {m : ℕ} {A : Type}

private theorem bit_real (b : Bool) : 0 ≤ (bit b:ℝ) ∧ (bit b:ℝ) ≤ 1 := by
  exact_mod_cast bit_range b

private theorem imb_real (t : Test m A) (r : Reg m) :
    -((N t:ℝ)*(fifth t:ℝ)) ≤ (fifth t:ℝ)*(imb r:ℝ) ∧
       (fifth t:ℝ)*(imb r:ℝ) ≤ (N t:ℝ)*(fifth t:ℝ) := by
  have p : 0 ≤ (fifth t:ℝ) := by unfold fifth Logic.sq; push_cast; positivity
  have e : m ≤ N t := by unfold N; omega
  have u := imbalance r
  have l : - (N t:ℝ) ≤ (imb r:ℝ) := by exact_mod_cast (show -(N t:ℤ) ≤ imb r by omega)
  have g : (imb r:ℝ) ≤ (N t:ℝ) := by exact_mod_cast (show imb r ≤ (N t:ℤ) by omega)
  constructor <;> linarith [mul_le_mul_of_nonneg_left l p,mul_le_mul_of_nonneg_left g p]

theorem readings (t : Test m A) (b : State m A) (h : Bounds t) :
    let B : ℝ := scaleBudget t
    |(low t b:ℝ)/8| ≤ B/4 ∧ |(high t b:ℝ)/8| ≤ B/4 ∧
      |(J t b:ℝ)/(20*(H t:ℝ))| ≤ B/4 := by
  have x := imb_real t b.X
  have y := imb_real t b.Y
  have d := bit_real (b.Y (t.second,true))
  have s := bit_real (b.X (t.first,true))
  have z := bit_real b.z
  have p := reserve t
  have hz : 0 < (H t:ℝ) := by exact_mod_cast H_pos t
  have f : 0 ≤ (fifth t:ℝ) := by unfold fifth Logic.sq; push_cast; positivity
  have e : (M t:ℝ) = 5*(fifth t:ℝ) := by unfold M; push_cast; rfl
  have k := Nat.cast_nonneg (α:=ℝ) (K t)
  have l := Nat.cast_nonneg (α:=ℝ) (ell t b)
  have u : (ell t b:ℝ) ≤ (K t:ℝ) := by exact_mod_cast ell_le t b
  have fg := mul_le_mul_of_nonneg_left z.2 f
  have fp := mul_nonneg f z.1
  have kg := mul_le_mul_of_nonneg_left z.2 k
  have kp := mul_nonneg k z.1
  rw [e] at p
  simp only [abs_le,low,high]
  push_cast
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  have w : -(M t:ℝ) ≤ (W t b:ℝ)/(H t:ℝ) ∧ (W t b:ℝ)/(H t:ℝ) ≤ (M t:ℝ) := by
    have h0 : -(H t:ℝ)*(M t:ℝ) < 20000*(W t b:ℝ) ∧
        20000*(W t b:ℝ) < (H t:ℝ)*(M t:ℝ) := by
      rw [neg_mul]
      exact_mod_cast W_bound h b
    have hp := mul_nonneg hz.le (show 0 ≤ (M t:ℝ) by linarith)
    rw [le_div_iff₀ hz,div_le_iff₀ hz]
    constructor <;> linarith
  have eq : (J t b:ℝ)/(20*(H t:ℝ)) =
      (M t:ℝ) * (2*((imb b.X:ℝ)-(imb b.Y:ℝ))+1)/20 + (W t b:ℝ)/(H t:ℝ) := by
    unfold J
    push_cast
    field_simp
  rw [e] at w
  rw [eq,e]
  constructor <;> linarith

end
end Bloom.Scale

import Blooming.ScaleDyadic
import Bloom.LogicWeight
import Blooming.ScaleImports

namespace Bloom.Scale
noncomputable section
open MachineGraph Logic
variable {m : ℕ} {A : Type}

def auxTotal (t : Test m A) :=
  sumBits t.as (fun k => t.weight (.inr (.inr k))) (fun _ => true)

def weightTotal (t : Test m A) : ℝ := (4*(m:ℝ)+1)*(M t:ℝ)+(auxTotal t:ℝ)

theorem aux_le (t : Test m A) : auxTotal t ≤ K t := by
  unfold K ell auxTotal; exact Nat.le_add_left ..

theorem scale_M (t : Test m A) :
    (M t:ℝ) = 10^8*(K t:ℝ)*((N t:ℝ)+1)^2 := by
  unfold M fifth Logic.sq
  push_cast
  ring

theorem scale_H (t : Test m A) :
    (H t:ℝ) = 10^4*((N t:ℝ)+1)^2 := by
  unfold H Logic.sq
  push_cast
  ring

theorem budget_formula (t : Test m A) :
    (scaleBudget t:ℝ) = 10^12*((N t:ℝ)+1)^5*((K t:ℝ)+1) := by
  unfold scaleBudget
  push_cast
  ring

theorem reserve (t : Test m A) :
    1000 * (((N t:ℝ)+1)*(M t:ℝ) + (K t:ℝ)+1+(H t:ℝ)) ≤ (scaleBudget t:ℝ) := by
  rw [scale_M,scale_H,budget_formula]
  let x : ℝ := N t + (1:ℝ)
  let y : ℝ := K t
  have a : 1 ≤ x := by unfold x; simp
  have b : 0 ≤ y := by unfold y; positivity
  have u : x^2 ≤ x^5 := pow_le_pow_right₀ a (by decide)
  have v : x^3*y ≤ x^5*y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a (by decide)) b
  have w : y ≤ x^5*y := le_mul_of_one_le_left b (one_le_pow₀ a)
  have g : 1 ≤ x^5 := one_le_pow₀ a
  change 1000*(x*(10^8*y*x^2)+y+1+10^4*x^2) ≤ 10^12*x^5*(y+1)
  linarith

theorem ranges (t : Test m A) :
    0 ≤ weightTotal t ∧ weightTotal t ≤ (scaleBudget t:ℝ) ∧
    0 < (H t:ℝ) ∧ (H t:ℝ) ≤ (scaleBudget t:ℝ) ∧
    (M t:ℝ) + (K t:ℝ) + 1 ≤ (scaleBudget t:ℝ) := by
  have u : (4:ℝ)*m+1 ≤ N t := by exact_mod_cast (show 4*m+1 ≤ N t by unfold N; omega)
  have v : (auxTotal t:ℝ) ≤ (K t:ℝ) := by exact_mod_cast aux_le t
  have a : 0 ≤ (M t:ℝ) := by rw [scale_M]; positivity
  have b : 0 < (H t:ℝ) := by exact_mod_cast H_pos t
  have p := reserve t
  have y := mul_le_mul_of_nonneg_right u a
  have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N t)) a
  have w : 0 ≤ (K t:ℝ) := Nat.cast_nonneg _
  unfold weightTotal
  refine ⟨by positivity,?_,b,?_,?_⟩
  all_goals linarith

def leftDrop (t : Test m A) : ℝ := ((Le t:ℝ) - (Lm t:ℝ))/8

theorem drop_range (t : Test m A) :
    0 < leftDrop t ∧ leftDrop t ≤ (scaleBudget t:ℝ) := by
  have r := (ranges t).2.2.2.2
  have a : 0 ≤ (M t:ℝ) := by rw [scale_M]; positivity
  have w : 0 ≤ (K t:ℝ) := Nat.cast_nonneg _
  unfold leftDrop Le Lm
  push_cast
  constructor <;> linarith

theorem tangent_target (t : Test m A) (A₀ s : ℝ) (hu : A₀ ≤ 278) :
    Real.sqrt (2*A₀*eps s*leftDrop t) ≤ 24*nu (scaleBudget t) s := by
  let B : ℝ := scaleBudget t
  have big : 1 ≤ B := by unfold B; exact_mod_cast terminal_budget t
  have top : 2*A₀ ≤ 24^2*B := by linarith
  have lim : leftDrop t ≤ B := (drop_range t).2
  have b : 0 < B := by linarith
  have d := (drop_range t).1
  change _ ≤ 24*nu B s
  unfold nu eps
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 24^2*B*s^4*B := by gcongr
    _ = _ := by ring

theorem target_square (t : Test m A) (A₀ s : ℝ) (ha : 0 ≤ A₀) :
    Real.sqrt (2*A₀*eps s*leftDrop t)^2 = 2*A₀*eps s*leftDrop t := by
  have d := (drop_range t).1
  unfold eps
  exact Real.sq_sqrt (by positivity)

theorem threshold_range (t : Test m A) (h : Bounds t) :
    let B : ℝ := scaleBudget t
    |(Lm t:ℝ) / 8| ≤ B/4 ∧ |(Le t:ℝ) / 8| ≤ B/4 ∧
    |(Um t:ℝ) / 8| ≤ B/4 ∧ |(Ue t:ℝ) / 8| ≤ B/4 := by
  have t0 := Nat.cast_nonneg (α:=ℝ) t.T
  have k : (t.T:ℝ) ≤ K t := by exact_mod_cast h.limit
  have p := reserve t
  have w : 0 < (H t:ℝ) := by exact_mod_cast H_pos t
  have a : 0 ≤ (M t:ℝ) := by rw [scale_M]; positivity
  have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N t)) a
  have e : (M t:ℝ) = 5*(fifth t:ℝ) := by unfold M; push_cast; rfl
  simp only [abs_le,Lm,Le,Um,Ue]
  push_cast
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem imbalance (r : Reg m) : -(m:ℤ) ≤ imb r ∧ imb r ≤ (m:ℤ) := by
  suffices ∀ l : List (Fin m), let a := (l.map (fun i =>
      bit (r (i,true))+bit (r (i,false))-1)).sum;
      -(l.length:ℤ) ≤ a ∧ a ≤ (l.length:ℤ) by
    simpa only [List.length_finRange,imb] using this (List.finRange m)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    cases h : r (i,true) <;> cases g : r (i,false) <;>
      simp [h,g,bit] at ih ⊢ <;> omega

end
end Bloom.Scale

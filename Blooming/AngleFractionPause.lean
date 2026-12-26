import Blooming.AngleFractionBound
import Blooming.PlanMargin

namespace Bloom.AngleFraction
noncomputable section

variable {M K T Δ t z : ℝ}

theorem pause_error (q : 0 < t) (p : 0 < Pause.B M K)
    (l : 0 < Pause.stop M K Δ) (u : Pause.stop M K Δ < 1) :
    0 ≤ Δ-Pause.B M K*parameter t (Pause.stop M K Δ) ∧
    Δ-Pause.B M K*parameter t (Pause.stop M K Δ) ≤ Δ*t^2 := by
  have e : Pause.B M K * Pause.stop M K Δ = Δ := by
    rw [Pause.stop,mul_div_cancel₀ _ p.ne']
  obtain ⟨a,b⟩ := inverse_bound q l u
  have r := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right l.le (show 1-Pause.stop M K Δ ≤ 1 by linarith)) (sq_nonneg t)
  have v := mul_le_mul_of_nonneg_left (b.trans r) p.le
  rw [mul_sub,e,← mul_assoc,e] at v
  exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left a p.le).trans e.le),v⟩

theorem robust (hT : 1 ≤ T) (hΔ : 2 ≤ Δ) (hK : T + Δ ≤ K)
    (hM : 100*(K+1) < M) (ht : 0 < t) (small : Δ*t^2 ≤ 1/4)
    (l : parameter t (Pause.stop M K Δ) ≤ z) (u : z ≤ 1) :
    0 ≤ z ∧ Pause.Ordinary M K T z Δ ∧
    (z = parameter t (Pause.stop M K Δ) → 1/8 ≤ Pause.L M K T z Δ - Pause.Le T) := by
  obtain ⟨ls,us,left,_⟩ := Pause.one_pause hT hΔ hK hM
  have p : 0 < Pause.B M K := by unfold Pause.B;linarith
  have a : 0 < Pause.A M K := by unfold Pause.A;linarith
  have low := mul_le_mul_of_nonneg_left l p.le
  have up := mul_le_mul_of_nonneg_left u p.le
  have w := mul_le_mul_of_nonneg_left u a.le
  have margin := (pause_error ht p ls us).2.trans small
  refine ⟨(interval ht ls us).1.le.trans l,?_,?_⟩
  · unfold Pause.Ordinary Pause.L Pause.U Pause.Lm Pause.Um
    unfold Pause.A Pause.B at *
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · intro e
    have good := mul_le_mul_of_nonneg_left (inverse_bound ht ls us).1 a.le
    rw [e]
    unfold Pause.L at left ⊢
    linarith

open Plan Reading Logic
variable {m : Nat} {A : Type} [DecidableEq A] {v : Test m A}
    {f : Word m} {i : A} {a : A → Bool}

theorem pause_inside (b : Bounds v) (p : Spare.Prepared v f i a) :
    0 < (pause v i:ℝ) ∧ (pause v i:ℝ) < 1 := by
  obtain ⟨l,h,k,r⟩ := p.inputs b
  have u := Pause.one_pause l h k r
  rw [pause_value];exact ⟨u.1,u.2.1⟩

theorem clears (b : Bounds v) (p : Spare.Prepared v f i a)
    (ht : 0 < t) (small : (Spare.weight v i:ℝ)*t^2 ≤ 1/4)
    (l : parameter t (pause v i:ℝ) ≤ z) (u : z ≤ 1) :
    Plan.Good v f i a .ordinary z ∧
    (z = parameter t (pause v i:ℝ) → Plan.Good v f i a .entry z) := by
  obtain ⟨h,k,n,r⟩ := p.inputs b
  rw [pause_value] at l ⊢
  obtain ⟨lo,⟨lowZ,highZ,ll,hh⟩,left⟩ := robust h k n r ht small l u
  have w := right_pair b f i a lo u
  have band : InRange v (level v f i a z) := by
    rw [level_eq p]
    unfold InRange
    constructor <;> linarith only [ll,hh]
  have up : 1/8 ≤ stopMark v - level v f i a z := by
    rw [level_eq p,stopping];exact highZ
  constructor
  · refine ⟨⟨?_,w _,?_⟩,band⟩
    · rw [left_eq p]
      simp only [Reading.lo,Lm]
      push_cast
      unfold Pause.Lm Pause.A at lowZ
      linarith only [lowZ]
    · rw [top_eq];exact up
  · intro e
    refine ⟨⟨?_,w _,?_⟩,band⟩
    · rw [left_eq p]
      simp only [Reading.lo,Le]
      push_cast
      specialize left e
      unfold Pause.Le at left
      linarith only [left]
    · rw [top_eq];exact up

end
end Bloom.AngleFraction

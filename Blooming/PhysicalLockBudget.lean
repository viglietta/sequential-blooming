import Blooming.PhysicalLockProbe
import Blooming.ScaleBudget

namespace Bloom.PhysicalLock
noncomputable section
open Logic Scale MachineGraph Reading Spatial
variable {m n : Nat} {A : Type} {t : Test m A} {s c : ℝ}

theorem imbalance (r : Reg m) : imb r ≤ (m:ℤ) := by
  have e (l : List (Fin m)) :
      (l.map (fun i => bit (r (i,true)) + bit (r (i,false)) - 1)).sum ≤ (l.length:ℤ) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have a := bit_range (r (j,true))
      have b := bit_range (r (j,false))
      omega
  simpa only [imb,List.length_finRange] using e (List.finRange m)

theorem left_max (t : Test m A) (b : State m A) :
    (ideal t .ordinary b).left ≤ (scaleBudget t:ℝ) := by
  have z0 := (bit_range b.z).1
  have u : 4*imb b.X + 5*imb b.Y - 5*bit b.z ≤ 5*(N t:ℤ) := by
    have x := imbalance b.X
    have y := imbalance b.Y
    unfold N
    omega
  have f : 0 ≤ fifth t := by unfold fifth Logic.sq; positivity
  have v := Int.mul_le_mul_of_nonneg_left u f
  have w : 0 ≤ (K t:ℤ)*bit b.z := mul_nonneg (by omega) z0
  have a : low t b - Lm t ≤ 8*(((N t:ℤ)+1)*M t+2*(K t:ℤ)+1) := by
    have g := (bit_range (b.X (t.first,true))).2
    have h := ell_le t b
    unfold low Lm M
    linarith
  have j : (low t b:ℝ) - (Lm t:ℝ) ≤ 8*(((N t:ℝ)+1)*(M t:ℝ)+2*(K t:ℝ)+1) := by
    exact_mod_cast a
  have k : 0 ≤ (K t:ℝ) := Nat.cast_nonneg _
  have e : 0 ≤ (M t:ℝ) := by rw [scale_M];positivity
  have p := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N t)) e
  change fraction (low t b-Lm t) 8 ≤ _
  unfold fraction
  push_cast
  linarith only [j,p,e,k,reserve t,(ranges t).2.2.1]

theorem small_left (h : Small (scaleBudget t:ℝ) c s) (b : State m A) :
    eps s * (ideal t .ordinary b).left ≤ kappa s := by
  have a := mul_le_mul_of_nonneg_left (left_max t b) (pow_pos h.pos 4).le
  have g := mul_le_mul_of_nonneg_left (h.Bt.trans h.unit) (pow_pos h.pos 3).le
  unfold eps kappa
  linarith only [a,g]

variable {d : Solid n} {x : Pose n} {i : Fin n}

def Guard (s : ℝ) (t : Test m A) (b : State m A) (d : Solid n) (x : Pose n) (i : Fin n) :=
  ∃ D R : ℝ, Low d x i D ∧ 923 ≤ R ∧
    |D - (eps s * (ideal t .ordinary b).left - kappa s * (R-830))| ≤ kappa s

theorem Guard.blocks {b : State m A} (p : Guard s t b d x i)
    (h : Small (scaleBudget t:ℝ) c s) (input : d.Input) : ¬ d.motion.Weak x i := by
  obtain ⟨D,R,r,z,m⟩ := p
  intro weak
  have g : 0 < kappa s := pow_pos h.pos 3
  linarith only [g,r.safe input weak,small_left h b,(abs_le.mp m).2,
    mul_le_mul_of_nonneg_left z g.le]

def Reclose (s : ℝ) (t : Test m A) (b : State m A) (d : Solid n) (x : Pose n) (i : Fin n) :=
  ∃ D D₀ : ℝ, Low d x i D ∧
    |D₀ - eps s * (ideal t .ordinary b).left| ≤ kappa s ∧ D ≤ D₀ - 3*kappa s

theorem Reclose.blocks {b : State m A} (p : Reclose s t b d x i)
    (h : Small (scaleBudget t:ℝ) c s) (input : d.Input) : ¬ d.motion.Weak x i := by
  obtain ⟨D,D₀,r,m,j⟩ := p
  intro weak
  linarith only [r.safe input weak,small_left h b,(abs_le.mp m).2,j,
    show 0 < kappa s from pow_pos h.pos 3]

end
end Bloom.PhysicalLock

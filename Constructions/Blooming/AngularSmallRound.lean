import Blooming.AngularSmallRoot
import Blooming.AngularSmallSeedChart

namespace Bloom.Angular.Fan.Round
open Plan.EmitPlane Spatial Search.Binary.Gen Complexity
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {n : Nat} {b : Seed n} {X : Type} {w : X → Word} {u : X → ℚ} {k : X → Nat}

def base (v : ℚ) := 6284099556 - 77446568880*v + 297735555600*(v*v)

theorem base_real (v : ℚ) : (base v : ℝ) = baseSq (v:ℝ) := by
  simp [base,baseSq,pow_two]

theorem base_fast (v : Q w u) : Q w (fun x => base (u x)) :=
  ((Q.const 6284099556).sub ((Q.const 77446568880).mul v)).add
    ((Q.const 297735555600).mul (v.mul v))

def invMag (q : ℚ) (p : Nat) := floorSqrt q⁻¹ p

theorem fast (v : Q w u) (p : Len w k) :
    Q w (fun x => invMag (u x) (k x)) := v.inv.root p

theorem error (q : ℚ) (p : Nat) (h : 0 ≤ (q:ℝ)) :
    0 ≤ (invMag q p:ℝ) ∧
    (invMag q p:ℝ) ≤ (Real.sqrt (q:ℝ))⁻¹ ∧
    (Real.sqrt (q:ℝ))⁻¹ < (invMag q p:ℝ) + Scale.dyadic p := by
  simpa only [invMag,Rat.cast_inv,Real.sqrt_inv] using
    root_error q⁻¹ p (by rw [Rat.cast_inv];exact inv_nonneg.mpr h)

def normalize (b : Seed n) (p : Nat) : Seed n :=
  {b with
    rScale := invMag 842805 p
    dScale := invMag (842805 * base b.u) p
    sScale := invMag (base b.u) p
    cScale := invMag 19395369 p}

theorem scales {a : X → Nat} {y : ∀ i, Seed (a i)}
    (v : Q w (fun x => (y x).u)) (p : Len w k) :
    Q w (fun x => (normalize (y x) (k x)).rScale) ∧
    Q w (fun x => (normalize (y x) (k x)).dScale) ∧
    Q w (fun x => (normalize (y x) (k x)).sScale) ∧
    Q w (fun x => (normalize (y x) (k x)).cScale) :=
  ⟨fast (Q.const 842805) p,fast ((Q.const 842805).mul (base_fast v)) p,
    fast (base_fast v) p,fast (Q.const 19395369) p⟩

theorem grid {p : Nat} (c : 60 ≤ p) : Scale.dyadic p ≤ 1/10^18 := by
  unfold Scale.dyadic
  have a := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) c
  exact one_div_le_one_div_of_le (by positivity) ((by norm_num : (10:ℝ)^18 ≤ 2^60).trans a)

theorem interval {q : ℚ} {p : Nat} {lo hi a b : ℝ}
    (c : 60 ≤ p) (h : lo ≤ (q:ℝ) ∧ (q:ℝ) ≤ hi)
    (pl : 0 < lo) (pb : 0 ≤ b)
    (left : (a + 1/10^18)^2 * hi ≤ 1) (right : 1 ≤ b^2 * lo) :
    a ≤ (invMag q p:ℝ) ∧ (invMag q p:ℝ) ≤ b := by
  have pos := pl.trans_le h.1
  have k := Real.sqrt_pos.mpr pos
  have r := error q p pos.le
  constructor
  · have z : a + 1/10^18 ≤ (Real.sqrt (q:ℝ))⁻¹ := by
      rw [← one_div,le_div_iff₀ k]
      have e : ((a+1/10^18) * Real.sqrt (q:ℝ))^2 ≤ 1 := by
        rw [mul_pow,Real.sq_sqrt pos.le]
        exact (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)).trans left
      nlinarith only [e]
    linarith only [z,grid c,r.2.2]
  · refine r.2.1.trans ?_
    rw [← one_div,div_le_iff₀ k]
    have e : 1 ≤ (b * Real.sqrt (q:ℝ))^2 := by
      rw [mul_pow,Real.sq_sqrt pos.le]
      exact right.trans (mul_le_mul_of_nonneg_left h.1 (sq_nonneg _))
    nlinarith only [e,mul_nonneg pb k.le]

end
end Bloom.Angular.Fan.Round

import Blooming.AngularSmallRoundFine

namespace Bloom.Angular.Fan.Round
open Plan.EmitPlane Spatial Search.Binary.Gen Complexity
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {n : Nat} {b : Seed n} {X : Type} {w : X → Word} {u : X → ℚ} {k : X → Nat}

open Plan Target

def Normalized (x : V) (p : Nat) :=
  1 - 10^9*Scale.dyadic p < mag x ∧ mag x ≤ 1

theorem norm {q : ℚ} {p : Nat} {x : V} (h : 0 < (q:ℝ) ∧ (q:ℝ) ≤ 10^18)
    (e : Spatial.sq x = (invMag q p:ℝ)^2 * (q:ℝ)) : Normalized x p := by
  obtain ⟨z,a,c⟩ := error q p h.1.le
  have k := Real.sqrt_pos.mpr h.1
  have r := inv_mul_cancel₀ k.ne'
  have l : Real.sqrt (q:ℝ) ≤ 10^9 := by nlinarith only [Real.sq_sqrt h.1.le,h.2]
  unfold Normalized
  rw [mag,e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq z]
  constructor
  · linarith only [r,mul_lt_mul_of_pos_right c k,
      mul_le_mul_of_nonneg_right l (Scale.dyadic_pos p).le]
  · exact (mul_le_mul_of_nonneg_right a k.le).trans r.le

theorem all (b : Seed n) (p : Nat) (h : Near b.u) :
    let a := normalize b p
    Normalized (real a.R) p ∧ Normalized (real a.D) p ∧ Normalized (real a.S) p ∧
    Normalized (real (a.cScale • EmitPlane.Support.fixedC.1)) p := by
  obtain ⟨x,y,z,_⟩ := base_form (normalize b p)
  have g := sqBase h
  refine ⟨norm (q:=842805) (by norm_num) ?_,
    norm (q:=842805 * base b.u) ?_ ?_,norm (q:=base b.u) ?_ ?_,
    norm (q:=19395369) (by norm_num) ?_⟩
  · rw [x,Rat.cast_ofNat]
    rfl
  · rw [Rat.cast_mul,Rat.cast_ofNat,base_real]
    constructor <;> linarith only [g]
  · rw [y,Rat.cast_mul,Rat.cast_ofNat,base_real]
    rfl
  · rw [base_real]
    constructor <;> linarith only [g]
  · rw [z,base_real]
    rfl
  · rw [transport_smul,square_scale]
    norm_num [normalize,EmitPlane.Support.fixedC,Spatial.sq,real,dot]

theorem Normalized.precise {x : V} {p : Nat} (h : Normalized x (p+30)) :
    |mag x - 1| < Scale.dyadic p := by
  have e : Scale.dyadic (p+30) = Scale.dyadic p / 2^30 := by
    simp only [Scale.dyadic,pow_add,div_div]
  rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
  have k := h.1
  rw [e] at k
  linarith only [k,Scale.dyadic_pos p]

end
end Bloom.Angular.Fan.Round

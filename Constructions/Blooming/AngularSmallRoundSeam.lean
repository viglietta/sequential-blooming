import Blooming.AngularSmallRoundWrite

namespace Bloom.Angular.Fan.Round
open Plan.EmitPlane Spatial Search.Binary.Gen Complexity
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {n : Nat} {b : Seed n} {X : Type} {w : X → Word} {u : X → ℚ} {k : X → Nat}

def cosine (b : Seed n) := b.cScale * (b.sScale * (2151293580*b.u-349116642))
def sine (b : Seed n) := b.cScale * (b.dScale * (983047752000*b.u))
def full (b : Seed n) := sine b * (1 - cosine b)⁻¹
def half (b : Seed n) (h : ℚ) := (full b - h) * (1 + full b*h)⁻¹
def cot (x : ℚ) := (1-x*x) * (2*x)⁻¹
def csc (x : ℚ) := (1+x*x) * (2*x)⁻¹

def finish (b : Seed n) (p : Nat) (h : ℚ) : Seed n :=
  let a := normalize b p
  let x := half a h
  {a with cot := cot x, csc := csc x}

def Strong (b : Seed n) := Fine b ∧
    22706/10^8 ≤ (b.cScale:ℝ) ∧ (b.cScale:ℝ) ≤ 22707/10^8

theorem strong {p : Nat} (c : 60 ≤ p) (h : Near b.u) :
    Strong (normalize b p) := ⟨fine c h,cScale b c⟩

theorem components (x : Strong b) :
    555/1000 ≤ (sine b:ℝ) ∧ (sine b:ℝ) ≤ 556/1000 ∧
    831/1000 ≤ (cosine b:ℝ) ∧ (cosine b:ℝ) ≤ 832/1000 := by
  have y : 983047752000 * (636456/10^6) ≤ (983047752000:ℝ) * b.u ∧
      (983047752000:ℝ) * b.u ≤ 983047752000 * (636458/10^6) := by
    constructor <;> linarith only [x.1.u]
  have z : 2151293580 * (636456/10^6) - 349116642 ≤ (2151293580:ℝ) * b.u - 349116642 ∧
      (2151293580:ℝ) * b.u - 349116642 ≤ 2151293580 * (636458/10^6) - 349116642 := by
    constructor <;> linarith only [x.1.u]
  have d := between (by norm_num) (by norm_num) x.2 (between (by norm_num) (by norm_num) x.1.d y)
  have s := between (by norm_num) (by norm_num) x.2 (between (by norm_num) (by norm_num) x.1.s z)
  unfold sine cosine
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [d,s]

theorem full_bounds (x : Strong b) : 82/25 ≤ (full b:ℝ) ∧ (full b:ℝ) ≤ 331/100 := by
  have r := components x
  have pos : 0 < 1 - (cosine b:ℝ) := by linarith only [r]
  unfold full
  push_cast
  rw [← div_eq_mul_inv,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> linarith only [r]

def Angle (h : ℝ) := 108/100 ≤ h ∧ h ≤ 109/100

theorem half_bounds (x : Strong b) {h : ℚ} (e : Angle h) :
    46/100 ≤ (half b h:ℝ) ∧ (half b h:ℝ) ≤ 51/100 := by
  have r := full_bounds x
  have w := between (by norm_num) (by norm_num) r e
  have pos : 0 < 1 + (full b:ℝ)*h := by linarith only [w]
  unfold half
  push_cast
  rw [← div_eq_mul_inv,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> linarith only [r,w,e.1,e.2]

theorem check {x : ℚ} (h : 46/100 ≤ (x:ℝ) ∧ (x:ℝ) ≤ 51/100) :
    0 < cot x ∧ (cot x:ℝ) ≤ 9/10 ∧ 0 < csc x ∧ (csc x:ℝ) ≤ 2 := by
  have pos : 0 < 2 * (x:ℝ) := by linarith only [h]
  have y := between (by norm_num) (by norm_num) h h
  have r : 0 < (cot x:ℝ) ∧ (cot x:ℝ) ≤ 9/10 ∧ 0 < (csc x:ℝ) ∧ (csc x:ℝ) ≤ 2 := by
    unfold cot csc
    push_cast
    rw [← div_eq_mul_inv,← div_eq_mul_inv,lt_div_iff₀ pos,div_le_iff₀ pos,
      lt_div_iff₀ pos,div_le_iff₀ pos]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [y,h]
  exact ⟨by exact_mod_cast r.1,r.2.1,by exact_mod_cast r.2.2.1,r.2.2.2⟩

end
end Bloom.Angular.Fan.Round

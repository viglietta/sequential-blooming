import Blooming.AngularSmallSenseSafe
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}
open Spatial PhysicalLock
variable {h : Fine c L} {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}
  {mode : Reading.Phase} {q g : ℝ} {w : Bits v}
open Spatial.Panel
variable {a : Fan.Axes} {D : table v} {u : Fin (size v+16) → Time}

namespace Rim
variable {x y t g w z : ℝ}

def Margin (x g z w t : ℝ) :=
  1 ≤ x*w-z*g ∧ 1 ≤ t*w-(x*w-z*g)-g*t

theorem lower (a : 10 ≤ x ∧ x ≤ 40) (b : 8 ≤ g ∧ g ≤ 30)
    (c : -90 ≤ z ∧ z ≤ -55) (d : 85 ≤ w ∧ w ≤ 140) (e : 1600 ≤ t) :
    Margin x g z w t := by
  have i : 850 ≤ x*w := by nlinarith only [a,d]
  have j : x*w ≤ 5600 := by nlinarith only [a,d]
  have k : z*g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [c]) (by linarith only [b])
  have l : -2700 ≤ z*g := by nlinarith only [b,c]
  have m : 88000 ≤ t*(w-g) := by nlinarith only [e,b,d]
  constructor <;> linarith only [i,j,k,l,m]

theorem upper (a : 1200 ≤ x ∧ x ≤ 2000) (b : |g| ≤ 1)
    (c : |z| ≤ 2500) (d : 60 ≤ w ∧ w ≤ 90) (e : 2900 ≤ t ∧ t ≤ 3100) :
    Margin x g z w t := by
  have i : 72000 ≤ x*w := by nlinarith only [a,d]
  have j : 54000 ≤ (t-x)*w := by nlinarith only [a,d,e]
  have k := mul_le_mul c b (abs_nonneg _) (by norm_num)
  have u : |t| ≤ 3100 := abs_le.mpr ⟨by linarith only [e.1],e.2⟩
  have l := mul_le_mul b u (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at k l
  constructor <;> linarith only [i,j,abs_le.mp k,abs_le.mp l]

theorem stable (a : 1 ≤ x) (b : |y| ≤ 1000000000) (l : 2000000000 ≤ L) :
    SafePair L x y := by
  refine ⟨by linarith only [a],?_⟩
  linarith only [(abs_le.mp b).1,l,le_mul_of_one_le_right (by linarith only [l] : 0 ≤ L) a]

private theorem mult {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem far (a : |x| ≤ 100000) (b : |g| ≤ 100000)
    (c : |z| ≤ 2500) (d : |w| ≤ 140) (e : |t| ≤ 3100) :
    |x*w-z*g| ≤ 1000000000 ∧ |t*w-(x*w-z*g)-g*t| ≤ 1000000000 := by
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp (mult a d),abs_le.mp (mult c b),abs_le.mp (mult e d),abs_le.mp (mult b e)]

variable {s : Fin n → Time}

theorem patch (r : Ray d s) (l : 2000000000 ≤ L) (b : 1 ≤ L * r.q r.y)
    (c : |r.triangle.z r.triangle.w| ≤ 2500) (j : |r.triangle.g r.triangle.w| ≤ 140)
    (e : |r.triangle.z r.triangle.v| ≤ 3100)
    (h : Margin (atPoint r r.triangle.z r.x) (atPoint r r.triangle.g r.x)
      (r.triangle.z r.triangle.w) (r.triangle.g r.triangle.w) (r.triangle.z r.triangle.v))
    (a : |atPoint r r.triangle.z r.y| ≤ 100000) (y : |atPoint r r.triangle.g r.y| ≤ 100000) :
    Patch L r := by
  have u := far a y c j e
  exact ⟨b,stable h.2 u.2 l,stable h.1 u.1 l⟩

end Rim
end
end Bloom.Angular.Sense

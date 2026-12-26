import Blooming.AngularSmallSenseContact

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

variable {s : Fin n → Time}

theorem Fine.patch (h : Fine c L) (v : Fixed) :
    2 * L^2 * (10000*L*kappa (τ c v)) < 1 := by
  have t := (h.tiny v).pos
  have p : 0 ≤ L := by linarith only [h.large]
  have m := (mul_le_mul_of_nonneg_left (h.tiny v).tiny p).trans h.bound
  have z := pow_le_pow_left₀ (mul_nonneg p t.le) m 3
  unfold kappa
  linarith only [z]

def atPoint (r : Ray d s) (f : V → ℝ) (x : V) :=
  f (d.relative s r.a r.b x)

def SafePair (L : ℝ) (x y : ℝ) := 0 < x ∧ -L*x ≤ y

structure Patch (L : ℝ) (r : Ray d s) : Prop where
  far : 1 ≤ L * r.q r.y
  first : SafePair L (atPoint r r.triangle.left r.x) (atPoint r r.triangle.left r.y)
  second : SafePair L (atPoint r r.triangle.right r.x) (atPoint r r.triangle.right r.y)

def Interior (L : ℝ) (r : Ray d s) :=
  SafePair L (atPoint r r.triangle.g r.x) (atPoint r r.triangle.g r.y)

private theorem direction {w e x y : ℝ} (h : Fine c L) (v : Fixed)
    (p : 1 ≤ L*w) (z : e < 0) (tiny : -e ≤ 10000*L*kappa (τ c v))
    (a : SafePair L x y) :
    0 < (1-(-e/(w-e)))*x + (-e/(w-e))*y := by
  have l : 0 < L := by linarith only [h.large]
  have b : 0 < w := pos_of_mul_pos_right (by linarith only [p] : 0 < L*w) l.le
  have r : 0 < w-e := by linarith only [z,b]
  have m : L*(-e) < w := by
    apply lt_of_mul_lt_mul_left _ l.le
    linarith only [p,h.patch v,mul_le_mul_of_nonneg_left tiny (sq_nonneg L)]
  apply pos_of_mul_pos_left _ r.le
  have t : ((1-(-e/(w-e)))*x + (-e/(w-e))*y) * (w-e) = w*x + (-e)*y := by
    field_simp
    ring
  rw [t]
  linarith only [mul_lt_mul_of_pos_right m a.1,mul_le_mul_of_nonneg_left a.2 (neg_nonneg.mpr z.le)]

private theorem mix_linear (r : Ray d s) (k : ℝ) :
    let a := d.relative s r.a r.b r.x
    let b := d.relative s r.a r.b r.y
    let z := Spatial.mix a b k
    r.triangle.left z = (1-k)*r.triangle.left a+k*r.triangle.left b ∧
    r.triangle.right z = (1-k)*r.triangle.right a+k*r.triangle.right b ∧
    r.triangle.g z = (1-k)*r.triangle.g a+k*r.triangle.g b := by
  simp only [PhysicalLock.Triangle.left,PhysicalLock.Triangle.right,PhysicalLock.Triangle.cap,
    PhysicalLock.Triangle.g,PhysicalLock.Triangle.z,Solid.dot_diff,mix_dot]
  constructor
  · ring
  constructor <;> ring

variable {r : Ray d s}

theorem Patch.pos (a : Patch L r) (l : 1 ≤ L) : 0 < r.q r.y :=
  pos_of_mul_pos_right (by linarith only [a.far] : 0 < L * r.q r.y) (by linarith only [l])

theorem Patch.cover (a : Patch L r) (h : Fine c L) (v : Fixed)
    (tiny : -r.q r.x ≤ 10000*L*kappa (τ c v)) (z : r.q r.x < 0) : r.Covered := by
  unfold Ray.Covered Ray.point Ray.contact
  rw [Solid.rel_mix,(mix_linear r _).1,(mix_linear r _).2.1]
  exact ⟨direction h v a.far z tiny a.first,direction h v a.far z tiny a.second⟩

theorem Patch.lower (a : Patch L r) (h : Fine c L) (v : Fixed)
    (tiny : -r.q r.x ≤ 10000*L*kappa (τ c v)) (b : Interior L r) :
    Lower d s (r.q r.x) := by
  refine ⟨r,rfl,a.pos h.large,fun z => ⟨a.cover h v tiny z,?_⟩⟩
  unfold Ray.point Ray.contact
  rw [Solid.rel_mix,(mix_linear r _).2.2]
  exact direction h v a.far z tiny b

theorem Patch.upper (a : Patch L r) (h : Fine c L) (v : Fixed)
    (tiny : -r.q r.x ≤ 10000*L*kappa (τ c v)) :
    Upper d s (r.q r.x) (r.g r.x) r.C := ⟨r,rfl,rfl,rfl,a.pos h.large,a.cover h v tiny⟩

end
end Bloom.Angular.Sense

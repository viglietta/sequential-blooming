import Blooming.AngularSmallAxis

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan
noncomputable section
variable {n : Nat} {r : Raw n} {f : Mesh.Frame n} {κ : ℝ}

structure Axes where
  R : V
  D : V
  S : V
  radial : mag R ≤ 2
  depth : mag D ≤ 2
  base : 1/2 ≤ mag S

variable (a : Axes)

def jump (f : Mesh.Frame n) (i : Fin n) := f.β i • (f.slope i • a.R - a.D)
def normal (f : Mesh.Frame n) : Nat → V
  | 0 => a.S
  | k+1 => normal f k + if h : k < n then jump a f ⟨k,h⟩ else 0

def endNormal (f : Mesh.Frame n) (κ : ℝ) := normal a f n + κ • a.R

structure Matches (r : Raw n) (f : Mesh.Frame n) (κ : ℝ) : Prop where
  panel : ∀ k (h : k ≤ n), Copies r (F k h) (normal a f k)
  guard : Copies r Pattern.W (endNormal a f κ)

theorem next (f : Mesh.Frame n) (i : Fin n) :
    normal a f (i.val+1) = normal a f i.val + jump a f i := by
  rw [normal,dite_eq_left i.isLt]

theorem increment (f : Mesh.Frame n) (i : Fin n) : mag (jump a f i) ≤ 3 * f.β i := by
  obtain ⟨h,l⟩ := f.inc i
  have p : 0 < f.slope i := by linarith
  rw [jump,mag_scale (f.pos _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (f.pos i).le
  apply (mag_sub ..).trans
  rw [mag_scale p]
  linarith only [a.depth,mul_le_mul_of_nonneg_left a.radial p.le,l]

theorem departure (f : Mesh.Frame n) (k : Nat) :
    mag (normal a f k - a.S) ≤ 3 * Mesh.sumTo f.β k := by
  induction k with
  | zero => simp [normal,mag_zero,Mesh.sumTo]
  | succ k ih =>
    rw [normal,Mesh.sumTo,mul_add,add_sub_right_comm]
    refine (mag_add ..).trans (add_le_add ih ?_)
    split
    · exact increment a f _
    simp [mag_zero]

theorem level (e : f.mass ≤ 1/4096) (k : Nat) (hk : k ≤ n) :
    1/4 ≤ mag (normal a f k) := by
  have g := mag_add (a.S - normal a f k) (normal a f k)
  rw [sub_add_cancel] at g
  have sym : mag (a.S - normal a f k) = mag (normal a f k - a.S) := by
    rw [mag,mag]
    congr 1
    simp only [Spatial.sq,dot,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [sym] at g
  linarith only [g,a.base,departure a f k,(f.mass_mono hk).trans e]

theorem beta (f : Mesh.Frame n) (i : Fin n) : f.β i ≤ f.mass := by
  have m := f.mass_mono (Nat.zero_le i.val)
  have h : 0 ≤ Mesh.sumTo f.β i.val := m
  have j := f.mass_mono (show i.val+1 ≤ n from i.isLt)
  rw [Mesh.increment f.β i] at j
  exact (le_add_of_nonneg_left h).trans j

variable {a}

theorem ordinary (s : r.Signs) (e : Matches a r f κ) (m : f.mass ≤ 1/4096) (i : Fin n) :
    mag (s.body.hinge (idx (.inr i))).w ≤ 12 * f.β i := by
  have b : mag (normal a f (i.val+1) - normal a f i.val) ≤ 3 * f.β i := by
    rw [next,add_sub_cancel_left]
    exact increment a f i
  have h : mag (normal a f (i.val+1) - normal a f i.val) ≤ 1/4 := by
    linarith only [b,(beta f i).trans m]
  have y := tilt s (.inr i) (e.panel (i.val+1) i.isLt) (e.panel i.val i.isLt.le)
    (level a m _ i.isLt) (level a m _ i.isLt.le) h
  linarith only [y,b]

theorem guard (s : r.Signs) (e : Matches a r f κ) (m : f.mass ≤ 1/4096)
    (h : 0 < κ) (k : κ ≤ 1/16) :
    mag (s.body.hinge (idx (.inl .guard))).w ≤ 8 * κ := by
  have b : mag (endNormal a f κ - normal a f n) ≤ 2*κ := by
    rw [endNormal,add_sub_cancel_left,mag_scale h,mul_comm]
    exact mul_le_mul_of_nonneg_right a.radial h.le
  have w : 1/4 ≤ mag (endNormal a f κ) := by
    have d := mag_sub (endNormal a f κ) (κ • a.R)
    rw [endNormal,add_sub_cancel_right,mag_scale h] at d
    have q := mag_sub (normal a f n) (normal a f n - a.S)
    rw [sub_sub_cancel] at q
    have p : mag (normal a f n - a.S) ≤ 3 * f.mass := departure a f n
    unfold endNormal
    linarith only [mul_le_mul_of_nonneg_left a.radial h.le,d,p,q,a.base,k,m]
  have y := tilt s (.inl .guard) e.guard (e.panel n le_rfl) w (level a m n le_rfl)
    (by linarith only [b,k])
  linarith only [y,b]

end
end Bloom.Angular.Fan

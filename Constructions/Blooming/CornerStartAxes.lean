import Blooming.CornerStartSpin

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Pattern Target Filter Topology
open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (Axes Window)
open Realize (mag_nn mag_add mag_sub)
open Spatial.Branch (drift finish)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample}

namespace Start

abbrev N (x : Sample) := Logic.N (register x.input)
abbrev body (x : Sample) := x.valid.signs.body
abbrev raw (x : Sample) := x.seed.planes.raw
abbrev idxZ (x : Sample) := idx (n:=N x) (.inl .Z)
abbrev idxW (x : Sample) := idx (n:=N x) (.inl .guard)
abbrev idxQ (x : Sample) := idx (n:=N x) (.inl .Q)

def z : V := (2,0,-15)
def H : V := (0,-1,0)
def s (x : Sample) := x.axes.S
def r (x : Sample) := x.axes.R
def d (x : Sample) := x.axes.D
def eps (x : Sample) := (x.seed.taper:ℝ)
def c (x : Sample) := (x.seed.cot:ℝ)
def w (x : Sample) := d x + eps x • r x
def p (x : Sample) := c x • s x - w x
def u (x : Sample) := cross (s x) (p x)
def tiny (x : Sample) := Scale.kappa x.t

variable (x : Sample)

theorem graph : Angular.Fan.Graph x.axes (raw x) x.fan x.slope (tiny x) :=
  (x.profile.window.fit x.profile.ordered).graph x.profile.window.sound x.profile.window.positive

theorem ortho :
    dot (r x) (d x) = 0 ∧ dot (r x) (s x) = 0 ∧ dot (d x) (s x) = 0 :=
  x.profile.window.ortho

theorem lengths :
    (9/10 ≤ Spatial.sq (r x) ∧ Spatial.sq (r x) ≤ 11/10) ∧
    (98/100 ≤ Spatial.sq (d x) ∧ Spatial.sq (d x) ≤ 102/100) ∧
    (98/100 ≤ Spatial.sq (s x) ∧ Spatial.sq (s x) ≤ 102/100) :=
  x.profile.window.lengths

theorem positive : 0 < eps x := by unfold eps; exact_mod_cast x.profile.pos
theorem axes : mag (r x) ≤ 2 ∧ mag (d x) ≤ 2 ∧ mag (s x) ≤ 2 :=
  ⟨x.axes.radial,x.axes.depth,x.profile.window.sound.ceiling⟩

structure Thin (x : Sample) : Prop where
  seam : eps x ≤ 1/10000
  acute : 3/4 ≤ c x
  step : tiny x ≤ 1/4096

theorem perpendicular : dot (s x) (w x) = 0 := by
  rw [w,dot_plus,dot_right,dot_swap _ (d x),dot_swap _ (r x),(ortho x).2.1,(ortho x).2.2]
  ring

variable {x}

theorem Thin.transverse (b : Thin x) : Spatial.sq (w x) ≤ 2 ∧ mag (w x) ≤ 2 := by
  have e : Spatial.sq (w x) = Spatial.sq (d x) + eps x^2*Spatial.sq (r x) := by
    have p (a q v : V) : dot (a+q) v = dot a v + dot q v := by simp [dot];ring
    have h : dot (d x) (r x) = 0 := (dot_swap ..).trans (ortho x).1
    simp only [Spatial.sq,w,p,dot_left,dot_plus,dot_right,h,(ortho x).1]
    ring
  have t : Spatial.sq (w x) ≤ 2 := by
    have m := mul_le_mul (pow_le_pow_left₀ (positive x).le b.seam 2) (lengths x).1.2
      (nonneg _) (sq_nonneg _)
    linarith only [m,e,(lengths x).2.1]
  exact ⟨t,by nlinarith only [t,mag_sq (w x)]⟩

theorem Thin.tilt (b : Thin x) : 1/2 ≤ dot (s x) (p x) := by
  rw [p,dot_minus,dot_right,perpendicular,sub_zero]
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ (3/4)*(98/100)) (mul_le_mul b.acute (lengths x).2.2.1
    (by norm_num) (by linarith only [b.acute]))

def Near (x : Sample) (n : V) := mag (n - s x) ≤ 1/1000

theorem Near.all {n : V} (q : Near x n) {a : V} (h : mag a ≤ 2) :
    |dot n a - dot (s x) a| ≤ 1/500 := by
  rw [dot_swap n,dot_swap (s x),←dot_minus,dot_swap]
  exact (dot_bound q h).trans (by norm_num)

theorem Near.base {n : V} (q : Near x n) : 1/2 ≤ dot n (s x) ∧ dot n (s x) ≤ 2 := by
  have h := abs_le.mp (q.all (axes x).2.2)
  have l := (lengths x).2.2
  unfold Spatial.sq at l
  constructor <;> linarith only [h,l]

theorem Near.forward {n : V} (q : Near x n) (b : Thin x) :
    |dot n (w x)| ≤ 1/100 := by
  have h := q.all b.transverse.2
  rw [perpendicular,sub_zero] at h
  exact h.trans (by norm_num)

theorem Near.inward {n : V} (q : Near x n) :
    0 ≤ dot (d x) n + x.slope * dot (s x) n := by
  have h := q.all (axes x).2.1
  rw [dot_swap (s x),(ortho x).2.2,sub_zero] at h
  rw [dot_swap,dot_swap (s x)]
  linarith only [(abs_le.mp h).1,mul_le_mul (show 1 ≤ x.slope from Past.width x.profile.window)
    q.base.1 (by norm_num) x.profile.small.side.le]

theorem Near.raise {n : V} (q : Near x n) {v : V} (b : Thin x)
    (g : 0 < dot (w x) v)
    (e : -dot (w x) v ≤ dot (s x) v ∧ dot (s x) v ≤ dot (w x) v/10) :
    0 < dot (drift n (u x)) v ∧ 0 < dot (finish n (s x) (p x)) v :=
  transport (perpendicular x) q.base (q.forward b)
    ((lengths x).2.2.2.trans (by norm_num)) b.transverse.1 g e b.tilt

end Start
end
end Bloom.Plan.MeshCert

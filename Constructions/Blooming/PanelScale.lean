import Blooming.PanelSplit
import Blooming.AngularSmallSeedChart

namespace Bloom.Angular.Fan.Gauge
open Spatial Pattern Plan
noncomputable section
variable {n : Nat} {a : Axes} {r : Raw n} {f z : Mesh.Frame n}
  {g : Gauge a} (m : g.Match f z) {κ δ : ℝ}

def β (g : Gauge a) (f : Mesh.Frame n) (i : Fin n) := g.D * f.β i / g.S
def slope (g : Gauge a) (f : Mesh.Frame n) (i : Fin n) := g.R * f.slope i / g.D
def point (g : Gauge a) (f : Mesh.Frame n) (i : Fin n) := f.start i / g.R
def line (g : Gauge a) (f : Mesh.Frame n) (i : Fin n) (x : ℝ) :=
  (x - g.point f i) * g.slope f i

structure Ordered (g : Gauge a) (f : Mesh.Frame n) : Prop where
  inc : ∀ i, 16/100 < g.slope f i ∧ g.slope f i < 17/100
  start : ∀ i, 788 < g.point f i ∧ g.point f i < 792
  first : ∀ i j, i < j → g.line f j 788 < g.line f i 788
  last : ∀ i j, i < j → g.line f j 832 < g.line f i 832

def Ordered.frame (o : g.Ordered f) : Mesh.Frame n where
  D x i := g.line f i x
  β := g.β f
  start := g.point f
  slope := g.slope f
  pos i := div_pos (mul_pos g.d (f.pos _)) g.s
  inc := o.inc
  band := o.start
  line _ _ := rfl
  strict r l u i j h := by
    have x := o.first i j h
    have y := o.last i j h
    rcases l.eq_or_lt with e|e
    · rwa [← e]
    have p := mul_le_mul_of_nonneg_left x.le (sub_nonneg.mpr u)
    have q := mul_lt_mul_of_pos_left y (sub_pos.mpr e)
    unfold Gauge.line at *
    linarith only [p,q]

theorem Ordered.exact (o : g.Ordered f) : g.Match f o.frame := by
  have p := g.s
  have q := g.r
  have t := g.d
  constructor <;> intro i <;> simp only [frame,β,slope,point] <;> field_simp

include m in
theorem Match.load_total : g.S * z.mass = g.D * f.mass := by
  have v (k : Nat) : g.S * Mesh.sumTo z.β k = g.D * Mesh.sumTo f.β k := by
    induction k with
    | zero => simp [Mesh.sumTo]
    | succ k ih =>
      simp only [Mesh.sumTo,mul_add,ih]
      split
      · rw [m.load]
      simp
  exact v n

include m in
theorem Match.load_bound (s : 0 < κ)
    (small : f.mass ≤ κ/16384) (p : 999/1000 ≤ g.R) (v : g.D ≤ 1001/1000) :
    2*z.mass ≤ κ*g.R/g.S/4096 := by
  rw [div_div,le_div_iff₀ (mul_pos g.s (by norm_num : (0:ℝ)<4096))]
  have l := mul_le_mul_of_nonneg_left small g.d.le
  linarith only [m.load_total,l,mul_le_mul_of_nonneg_right p s.le,
    mul_le_mul_of_nonneg_left v s.le,s]

end
end Bloom.Angular.Fan.Gauge

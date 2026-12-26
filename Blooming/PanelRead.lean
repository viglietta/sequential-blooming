import Blooming.PanelSensor
import Blooming.PanelGauge
import Blooming.AngularSmallSenseLoad

namespace Bloom.Angular.Fan.Gauge
open Spatial Pattern Plan Spatial.Panel
noncomputable section
variable {n : Nat} {a : Axes} {r : Raw n} {f z : Mesh.Frame n}
  {g : Gauge a} (m : g.Match f z) {κ δ : ℝ}

theorem read_axes (g : Gauge a) (x : V) :
    dot a.R x = g.R * (g.c.read x).1 ∧ dot a.D x = g.D * (g.c.read x).2.1 ∧
    dot a.S x = g.S * (g.c.read x).2.2 := by
  rw [←g.c.scalar,←g.c.scalar a.D,←g.c.scalar a.S,g.radial,g.depth,g.height]
  simp [dot]

include m in
theorem Match.step (i : Fin n) (x : V) :
    g.S * (z.β i * ((g.c.read x).2.1 - z.D (g.c.read x).1 i)) =
      f.β i * (dot a.D x - f.D (dot a.R x) i) := by
  have u := m.convert i
  rw [f.line,z.line,(g.read_axes x).1,(g.read_axes x).2.1]
  linear_combination (g.c.read x).2.1 * m.load i - (g.c.read x).1 * u.1 + u.2

def rawReading (s : Fin (n+16) → Time) (f : Mesh.Frame n) (r d : ℝ) (j : Nat) :=
  Mesh.sumTo (fun i => (1-(s (hinge i)).val) * (f.β i * (d - f.D r i))) j

variable {d : Solid (n+16)} (b : Strip d) (s : Fin (n+16) → Time)
theorem read_sensor {b : Strip d} (t : g.Match f b.frame) (x : V) (k : Nat) :
    g.S * b.sensor s (g.c.read x) k = rawReading s f (dot a.R x) (dot a.D x) k := by
  unfold Strip.sensor rawReading
  induction k with
  | zero => simp [Mesh.sumTo]
  | succ k ih =>
    rw [Mesh.sumTo,Mesh.sumTo,mul_add,ih]
    split
    next h => rw [mul_left_comm g.S,t.step]
    simp

theorem takeSum (w : Fin n → ℝ) (k : Nat) (h : k ≤ n) :
    (((List.finRange n).take k).map w).sum = Mesh.sumTo w k := by
  induction k with
  | zero => simp [Mesh.sumTo]
  | succ k ih =>
    have j : k < (List.finRange n).length := by simpa using (show k < n from h)
    rw [Mesh.sumTo,dite_eq_left (show k < n from h),List.take_succ_eq_append_getElem j,
      List.map_append,List.sum_append,ih (by omega)]
    simp

end
end Bloom.Angular.Fan.Gauge

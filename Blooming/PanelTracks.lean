import Blooming.PanelRead
import Blooming.PanelBounds
import Blooming.PanelSignal

namespace Bloom.Angular.Fan.Gauge
open Spatial Pattern Plan Spatial.Panel
noncomputable section
variable {n : Nat} {a : Axes} {r : Raw n} {f z : Mesh.Frame n}
  {g : Gauge a} (m : g.Match f z) {κ δ : ℝ}

def tracks (a : Axes) (x y : V) (signal fee : ℝ) :=
  |dot a.R (y-x)| ≤ fee ∧ |dot a.D (y-x)| ≤ fee ∧ |dot a.S y - signal| ≤ fee

theorem tracks_of_error {x y : V} {signal fee : ℝ} (g : Gauge a)
    (h : Strip.Error (g.c.read x) (g.c.read y) signal fee)
    (lim : g.R ≤ 2 ∧ g.D ≤ 2 ∧ g.S ≤ 2) :
    tracks a x y (g.S * signal) (2 * fee) := by
  have u {p c : ℝ} (l : 0 < c) (r : c ≤ 2) (m : |p| ≤ fee) : |c * p| ≤ 2 * fee := by
    rw [abs_mul,abs_of_pos l]
    exact mul_le_mul r m (abs_nonneg _) (by norm_num)
  unfold tracks
  rw [(g.read_axes _).1,(g.read_axes _).2.1,(g.read_axes _).2.2,g.c.minus,←mul_sub]
  exact ⟨u g.r lim.1 h.radial,u g.d lim.2.1 h.depth,u g.s lim.2.2 h.height⟩

theorem upper {x : V} (g : Gauge a) (u : 999/1000 ≤ g.R) (w : 999/1000 ≤ g.D)
    (r : |dot a.R x| ≤ 5000) (t : |dot a.D x| ≤ 5000) :
    |(g.c.read x).1| ≤ 6000 ∧ |(g.c.read x).2.1| ≤ 6000 := by
  rw [(g.read_axes x).1,abs_mul,abs_of_pos g.r] at r
  rw [(g.read_axes x).2.1,abs_mul,abs_of_pos g.d] at t
  constructor
  · linarith only [r,mul_le_mul_of_nonneg_right u (abs_nonneg (g.c.read x).1)]
  linarith only [t,mul_le_mul_of_nonneg_right w (abs_nonneg (g.c.read x).2.1)]

end
end Bloom.Angular.Fan.Gauge

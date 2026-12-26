import Blooming.EmitPlaneRay
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

open Set
variable {p : PhysicalTest.Point} {x : Pose (dim X)} {i : Fin (dim X)}

structure Scan22 (X : Sample) (p : PhysicalTest.Point) (x : Pose (dim X)) (i : Fin (dim X)) where
  w : ℝ → Time
  cont : Continuous fun u => (w u).val
  range : ∀ u, UpperSite22 X p (time.sweep x i (w u))

namespace Scan22
variable (z : Scan22 X p x i)

def state (u : ℝ) := time.sweep x i (z.w u)
def q (u : ℝ) := height X p (z.state u) 4
def g (u : ℝ) := shade X p (z.state u) 4

private theorem positive (b : UpperBox X) (u : ℝ) :
    0 < (upperRay22 X p (z.state u) b).q (pos X 22) := by
  rw [height_eq22 X p (z.state u) (z.range u).opened]
  exact zero_lt_one.trans_le (z.range u).positive

def curve (h : Fine c L) (large : 2000000000 ≤ L) (b : UpperBox X)
    (tiny : ∀ u ∈ Icc (0:ℝ) 1, -z.q u ≤ sizeError c X.input L) :
    Curve (body X) x i := by
  let a := upperRay22 X p (z.state 0) b
  refine a.trace x i z.cont (fun u => z.positive b u) ?_
  intro u k
  apply ((z.range u).patch large b).cover h X.input
  change -(upperRay22 X p (z.state u) b).q (pos X 4) ≤ _
  rw [height_eq22 X p (z.state u) (z.range u).opened]
  exact tiny u k

theorem geometry (h : Fine c L) (large : 2000000000 ≤ L) (b : UpperBox X)
    (tiny : ∀ u ∈ Icc (0:ℝ) 1, -z.q u ≤ sizeError c X.input L) :
    ∃ f : Curve (body X) x i, f.q = z.q ∧ f.g = z.g := by
  refine ⟨z.curve h large b tiny,funext fun u => ?_,funext fun u => ?_⟩
  · exact height_eq22 X p (z.state u) (z.range u).opened b 4
  · exact shade_eq22 X p (z.state u) (z.range u).opened b 4

end Scan22
end Local
end
end Bloom.Angular.Sense

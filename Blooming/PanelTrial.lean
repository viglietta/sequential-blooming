import Blooming.PanelTrio
import Blooming.PanelView
import Blooming.PanelLateral
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Realize Target
open Cert.Ref.Panel (pt U)
open Cert.Ref (bounds)
open Pattern
namespace Trend
variable (g : Trend ℱ c X v)

open Trace (Flag)
open Angular.Fan (transport_sub transport_smul)

open Angular.Sense.Local
variable {s : ∀ i, Fin (dim (X i)) → Time}
open Cert.Ref
def floor_map (x : PhysicalTest.Point) (p : Spatial.V) :=
  dot (arm x) p • stage x (arm x) + dot (Accuracy.side x) p • stage x (Accuracy.side x)

set_option maxHeartbeats 750000 in
theorem predicted {x : PhysicalTest.Point} (b : Cert.Brackets bounds x) (d : Correct.Settings) :
    floor_map x (Trial.ev d x Correct.V0) = Trial.predicted d x := by
  rw [floor_map,Trial.project,Correct.arm,Correct.leg,Correct.R,Correct.D,Trial.lifted,
    Trial.lifted,Trial.lifted,Trial.lifted,Panel.cross_pt,Panel.unit_pt,Panel.cross_pt,
    ←Panel.rawChild x,Accuracy.side,stage_arm b,stage_side b]
  rfl

theorem zero_axis (x : PhysicalTest.Point) :
    dot (U x .c) (pt x Tangent.D4) = 0 := by
  rw [Panel.rawChild,Spatial.dir,dot_left,orthogonal,mul_zero]

theorem predicted_initial {x : PhysicalTest.Point} (b : Cert.Brackets bounds x) :
    floor_map x (pt x Tangent.D4) = pt x Tangent.tip := by
  rw [← Still.beam x b,← predicted b,Still.v0 x b]

theorem at_slope (b : Cert.Brackets bounds v) (p : Spatial.V) :
    floor_map v p + dot (U v .c) p • pt v Tangent.normal = stage v p := by
  rw [←stage_normal b]
  exact (trio_stage b p).symm

include g
theorem reading (s : ∀ i, Fin (dim (X i)) → Time) :
    Near ℱ (precision X) (fun i => dot (U (refAt c X i) .c) (tip4 (X i) (s i)))
      (fun i => tipS (X i) (s i)) 0 :=
  (g.axis_S.symm.dot (Close.same _ (g.tracked s))).change (fun _ => rfl) (fun _ => rfl)
    (zero_axis v)

def knock (t : ℚ) (x : Sample) (u : Fin (dim x) → Time) :=
  Trial.tip t x.input + tipS x u • pt (Trial.base t x.input) Tangent.normal

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

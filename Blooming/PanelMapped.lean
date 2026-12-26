import Blooming.PanelPitch
import Blooming.AngularSmallSenseCorners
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

def carry (x : Sample) (u : Fin (dim x) → Time) (p : V) :=
  mapW x.input (body x) u p

theorem carry_eq (x : Sample) (u : Fin (dim x) → Time) (p : V) :
    carry x u p = (body x).action.place u x.specimen.tail p := by
  apply ((body x).action.inject u ((body x).tree.path (origin x.input)) _ _).mp
  change (body x).world u (origin x.input) ((body x).relative u (wall x.input) (origin x.input) p) = _
  refine ((body x).common u (wall x.input) (origin x.input) p).trans ?_
  change (body x).action.place u ((body x).tree.path (x.specimen.face .guard)) _ = _
  unfold body
  erw [x.specimen.guard_path,Action.append]
  rfl

include g
theorem carried {P : α → V} {p : V} (r : Tendsto P ℱ (𝓝 p))
    (s : ∀ i, Fin (dim (X i)) → Time) :
    Tendsto (fun i => carry (X i) (s i) (P i)) ℱ (𝓝 p) := by
  have f := g.past.flight g.box
  have m : Tendsto (fun i => mag (P i)) ℱ (𝓝 (mag p)) := (Realize.tend_dot r r).sqrt
  have e := f.tail.mul (m.const_add 1)
  rw [zero_mul] at e
  have t : Tendsto (fun i => carry (X i) (s i) (P i) - P i) ℱ (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e (fun _ => dist_nonneg) ?_
    intro i
    apply (dist_le_mag ..).trans
    rw [sub_zero,carry_eq]
    exact chain_motion ..
  simpa using t.add r

abbrev tip4 (x : Sample) (u : Fin (dim x) → Time) :=
  carry x u (x.ptAt 4)

abbrev tipS (x : Sample) (u : Fin (dim x) → Time) := dot x.axes.S (tip4 x u)

theorem tracked (s : ∀ i, Fin (dim (X i)) → Time) :
    Tendsto (fun i => tip4 (X i) (s i)) ℱ (𝓝 (pt v Cert.Ref.Tangent.D4)) :=
  g.carried g.corner4.left s

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

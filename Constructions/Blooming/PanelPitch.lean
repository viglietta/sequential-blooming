import Blooming.PanelFrameError
import Blooming.AngularSmallSenseGround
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

def Viewing (x : Sample) (u : Fin (dim x) → Time) :=
  (u (x.specimen.index .P)).val = 0 ∧ (u (x.specimen.index .R)).val = 0 ∧
  (u (x.specimen.index .V)).val = 0 ∧
  (u (x.specimen.index .C)).val = 1 ∧ (u (x.specimen.index .Q)).val = 1

theorem view {x : Sample} {u : Fin (dim x) → Time} (b : Viewing x u) (p : V) :
    (body x).world u (origin x.input) p =
    ((body x).hinge (x.specimen.index .C)).act 1
      (((body x).hinge (x.specimen.index .Q)).act 1 p) := by
  let z := fun j => (u (x.specimen.index j)).val
  have e := x.specimen.on_route u z (fun _ => rfl) .Q (by decide) p
  have a : z .P = 0 := b.1
  have r : z .R = 0 := b.2.1
  have m : z .V = 0 := b.2.2.1
  have l : z .C = 1 := b.2.2.2.1
  have f : z .Q = 1 := b.2.2.2.2
  simp only [Data.follow,Pattern.fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,a,r,m,l,f,
    Hinge.initial] at e
  exact e

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

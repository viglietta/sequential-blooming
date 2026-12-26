import Blooming.AngularSmallSenseTrend
import Blooming.PanelSigned
import Blooming.AngularSmallSenseVertices
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local

def FixedBase (x : Sample) (u : Fin (dim x) → Time) :=
  (u (x.specimen.index .A)).val = 0 ∧ (u (x.specimen.index .G)).val = 0 ∧
    (u (x.specimen.index .a)).val = 0

theorem planted {x : Sample} {u : Fin (dim x) → Time} (b : FixedBase x u) (p : V) :
    (body x).world u (A x) p = p := by
  let z := fun j => (u (x.specimen.index j)).val
  have e := x.specimen.on_route u z (fun _ => rfl) .a (by decide) p
  have a : z .A = 0 := b.1
  have g : z .G = 0 := b.2.1
  have h : z .a = 0 := b.2.2
  simp only [Data.follow,Pattern.fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,a,g,h,
    Hinge.initial] at e
  exact e

def vectorQ (x : Sample) (u : Fin (dim x) → Time) :=
  (body x).world u (origin x.input) x.axes.S - (body x).world u (origin x.input) 0
def shiftQ (x : Sample) (u : Fin (dim x) → Time) :=
  dot (vectorQ x u) ((body x).world u (origin x.input) 0)

private theorem level {n : ℕ} (d : Solid n) (u : Fin n → Time) (f g : Fin (n+1)) (p a : V) :
    dot a (d.relative u f g p) =
    dot (d.world u g a - d.world u g 0) (d.world u f p) -
    dot (d.world u g a - d.world u g 0) (d.world u g 0) := by
  rw [←Solid.dot_diff,←Solid.common d u f g p,Contact.paired,sub_zero,sub_zero]

theorem level_ground {x : Sample} {u : Fin (dim x) → Time} (b : FixedBase x u) (p : V) :
    dot x.axes.S ((body x).relative u (A x) (origin x.input) p) =
    dot (vectorQ x u) p - shiftQ x u := by
  have e := level (body x) u (A x) (origin x.input) p x.axes.S
  rw [planted b] at e
  exact e

end
end Bloom.Plan.MeshCert.Accuracy

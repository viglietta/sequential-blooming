import Blooming.AngularSmallSenseShadow
import Blooming.AngularSmallSenseTruth
import Blooming.PanelIdeal
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local
open Reference (truth)

def wallNormal (x : Sample) := x.specimen.body.plane (number Pattern.W)
def wallOffset (x : Sample) := x.specimen.body.offset (number Pattern.W)

theorem Trend.wallNormal (h : Trend ℱ c X truth) :
    Close ℱ (shift X) (fun i => Accuracy.wallNormal (X i))
      (fun _ => U truth .c) (U truth .c) := by
  have k := child_one h.box
  refine (h.wall_near.unit (zero_lt_one.trans_eq k.symm)).change (fun i => ?_)
    (fun _ => unit_dir k) (unit_dir k)
  change dir _ = (X i).valid.signs.body.plane (number Pattern.W)
  rw [(X i).valid.signs.plane_eq];rfl

theorem Trend.wallOffset (h : Trend ℱ c X truth) :
    Near ℱ (shift X) (fun i => Accuracy.wallOffset (X i)) (fun _ => 0) 0 := by
  have k := child_one h.box
  have p := zero_lt_one.trans_eq k.symm
  have g := ((Near.const ℱ (shift X) 1).div (h.wall_near.norm p) (mag_pos p).ne').mul h.wall_offset
  refine g.change (fun i => ?_) (fun _ => mul_zero _) (mul_zero _)
  change _ = (X i).valid.signs.body.offset (number Pattern.W)
  rw [(X i).valid.signs.offset_eq];rfl

variable {s : ∀ i, Fin (dim (X i)) → Time}
def moveAxis (x : Sample) (u : Fin (dim x) → Time) (y : V) :=
  viewW x u y - viewW x u 0

structure View (ℱ : Filter α) (X : α → Sample) (s : ∀ i, Fin (dim (X i)) → Time) : Prop where
  base : ∀ i, Base (X i) (s i)
  zero : Close ℱ (shift X) (fun i => viewQ (X i) (s i) 0) (fun _ => 0) 0
  radial : Close ℱ (shift X) (fun i => viewQ (X i) (s i) (X i).axes.R)
    (fun _ => Trend.stage truth (arm truth)) (Trend.stage truth (arm truth))
  depth : Close ℱ (shift X) (fun i => viewQ (X i) (s i) (X i).axes.D)
    (fun _ => Trend.stage truth (side truth)) (Trend.stage truth (side truth))
  normal : Close ℱ (shift X) (fun i => viewQ (X i) (s i) (wallNormal (X i)))
    (fun _ => pt truth Tangent.normal) (pt truth Tangent.normal)
  height : Close ℱ (shift X) (fun i => viewQ (X i) (s i) (X i).axes.S)
    (fun _ => pt truth Tangent.normal) (pt truth Tangent.normal)

namespace View
variable (j : View ℱ X s) (h : Trend ℱ c X truth)
include j h

theorem anchor : Close ℱ (shift X) (fun i => viewW (X i) (s i) 0) (fun _ => 0) 0 :=
  (h.shadow s (F:=fun _ => 0) tendsto_const_nhds j.zero.left).trans j.zero

theorem transport {F : α → V} {a y : V} (p : Tendsto F ℱ (𝓝 a))
    (g : Close ℱ (shift X) (fun i => viewQ (X i) (s i) (F i)) (fun _ => y) y) :
    Close ℱ (shift X) (fun i => moveAxis (X i) (s i) (F i)) (fun _ => y) y :=
  (((h.shadow s p g.left).trans g).sub (j.anchor h)).change
    (fun _ => rfl) (fun _ => sub_zero _) (sub_zero _)

end View
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.EmitPlaneVerticalLimit

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Vertical
open Realize (Data)
open Trace (Flag Compute)
open Cert.Ref.Tangent (Y D4)
open Angular.Sense.Local (pos)
open Trend (Viewing carry)
open Spatial.Solid (put)
open Release (normalB)
variable {x : Sample} {s : Fin (dim x) → Time}
set_option maxHeartbeats 600000
open Cert.Ref (F stop Kc y)
open Cert.Ref.Tangent (L m edge)
open Cert.Ref.Panel (axis_pt unitF unitE cross_pt W_C)

def jet := Cert.Ref.axis F y
  (Cert.V.cross edge (Cert.Ref.axis edge (stop*Kc) D4))

theorem jet_eq : firstRef (pt truth D4) = pt truth jet := by
  rw [firstRef,W_C Reference.at_root.1,turn_scale,one_mul,jet,
    axis_pt truth (unitF truth),cross_pt,axis_pt truth (unitE truth)]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem fast : 40 < dot (pt truth Y) (firstRef (pt truth D4)) := by
  have h := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=Cert.V.dot Y jet-40) (by decide +kernel)
  change 0 < dot (pt truth Y) (pt truth jet) - ((40:ℤ):ℝ) at h
  rw [jet_eq]
  rwa [Int.cast_ofNat,sub_pos] at h

theorem upward : 0 < dot normalB (firstRef (pt truth D4)) := by
  have h := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=Cert.V.dot L jet - m*Cert.V.dot F jet) (by decide +kernel)
  rw [jet_eq,normalB,dot_swap,dot_minus,dot_right,dot_swap (pt truth jet),
    dot_swap (pt truth jet)]
  exact h
end Vertical
end
end Bloom.Plan.MeshCert.Accuracy

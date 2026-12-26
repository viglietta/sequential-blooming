import Blooming.AngularSmallSenseView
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
namespace Trend

def staff := Cert.Ref.axis Cert.Ref.F Cert.Ref.y Tangent.edge
def rope := Cert.Ref.axis Cert.Ref.F Cert.Ref.y (Cert.Ref.axis Tangent.edge (-Cert.Ref.h) Tangent.dir)

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem staff_ok : Reference.Valid staff.x ∧ Reference.Valid staff.y ∧ Reference.Valid staff.z := by
  repeat' apply And.intro
  all_goals unfold Reference.Valid;decide +kernel

theorem rope_ok : Reference.Valid rope.x ∧ Reference.Valid rope.y ∧ Reference.Valid rope.z := by
  repeat' apply And.intro
  all_goals unfold Reference.Valid;decide +kernel

variable (h : Trend ℱ c X truth)
include h
variable {s : ∀ i, Fin (dim (X i)) → Time}

theorem framed {f : Pt} (a : Reference.Valid f.x ∧ Reference.Valid f.y ∧ Reference.Valid f.z) :
    Close ℱ (shift X) (fun i => pt (Trial.base (c i) (X i).input) f)
      (fun _ => pt truth f) (pt truth f) :=
  ⟨h.eval_near a.1,h.eval_near a.2.1,h.eval_near a.2.2⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

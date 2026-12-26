import Blooming.PanelIdeal
import Blooming.PanelPivotV
import Blooming.PanelPitch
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

include g
variable {s : ∀ i, Fin (dim (X i)) → Time}
theorem placed (w : ∀ i, Viewing (X i) (s i)) {P Q : α → V} {p : V}
    (b : Close ℱ (precision X) P Q p) :
    Close ℱ (precision X) (fun i => (body (X i)).world (s i) (origin (X i).input) (P i))
      (fun i => stage (refAt c X i) (Q i)) (stage v p) := by
  have a := by_close (j:=.Q) (k:=.V) (by decide) rfl g.fixedQ g.fixedV (halves g.box).2.2 b
  have t := by_close (j:=.C) (k:=.R) (by decide) rfl (fixedC (c:=c) (X:=X))
    g.fixedR (Cert.Ref.Panel.face_sign g.box).1.ne' a
  exact t.change (fun i => (view (w i) _).symm) (fun _ => rfl) rfl

theorem home (w : ∀ i, Viewing (X i) (s i)) :
    Close ℱ (precision X) (fun i => (body (X i)).world (s i) (origin (X i).input) 0)
      (fun _ => 0) 0 :=
  (g.placed w (Close.const _ _ 0)).change (fun _ => rfl) (fun _ => stage_zero _) (stage_zero _)

theorem normal_Q (w : ∀ i, Viewing (X i) (s i)) :
    Close ℱ (precision X) (fun i => vectorQ (X i) (s i))
      (fun i => pt (refAt c X i) Cert.Ref.Tangent.normal) (pt v Cert.Ref.Tangent.normal) :=
  ((g.placed w g.axis_S).sub (g.home w)).change (fun _ => rfl)
    (fun i => (sub_zero _).trans (stage_normal (within i))) ((sub_zero _).trans (stage_normal g.box))

theorem shift_Q (w : ∀ i, Viewing (X i) (s i)) :
    Near ℱ (precision X) (fun i => shiftQ (X i) (s i)) (fun _ => 0) 0 :=
  ((g.normal_Q w).dot (g.home w)).change (fun _ => rfl) (fun _ => by simp [dot]) (by simp [dot])

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

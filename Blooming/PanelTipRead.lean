import Blooming.PanelTipTransport
import Blooming.PanelB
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
include g in
theorem observed (w : ∀ i, Viewing (X i) (s i)) :
    Close ℱ (precision X) (fun i => viewed (X i) (s i) 4)
      (fun i => knock (c i) (X i) (s i)) (pt v Tangent.tip) := by
  have z := g.placed w (Close.same _ (g.tracked s))
  rw [←at_slope g.box, zero_axis, zero_smul,add_zero,predicted_initial g.box] at z
  refine (z.trans (g.stepped s)).change ?_ (fun _ => rfl) rfl
  intro i
  exact ((body (X i)).common (s i) (wall (X i).input) (origin (X i).input) ((X i).ptAt 4))

theorem same_g (a b : PhysicalTest.Point) (p : Spatial.V) :
    Trial.edge a p = Trial.edge b p := by
  change PanelB.g a p = PanelB.g b p
  simp only [PanelB.g,PanelB.normal,PanelB.direction,PanelB.base,PanelB.slope]

theorem same_q (a b : PhysicalTest.Point) (p : Spatial.V) :
    Trial.sensor a p = Trial.sensor b p := by
  change PanelB.q a p = PanelB.q b p
  simp only [PanelB.q,PanelB.Y]

theorem affine_pair {P Q : α → Spatial.V} {p : Spatial.V}
    (u : Close ℱ (precision X) P Q p) (a : α → PhysicalTest.Point) (v : PhysicalTest.Point) :
    Near ℱ (precision X) (fun i => Trial.edge (a i) (P i)) (fun i => Trial.edge (a i) (Q i))
      (Trial.edge v p) ∧
    Near ℱ (precision X) (fun i => Trial.sensor (a i) (P i)) (fun i => Trial.sensor (a i) (Q i))
      (Trial.sensor v p) := by
  have t := ((Close.const ℱ (precision X) (pt v Tangent.L)).dot u).sub
    ((Near.const _ _ (Panel.eval v Tangent.m)).mul ((Close.const _ _ (pt v F)).dot u))
  have m := t.sub (Near.const _ _ (dot (pt v Tangent.L) (pt v Tangent.baseB) -
    Panel.eval v Tangent.m * dot (pt v F) (pt v Tangent.baseB)))
  exact ⟨m.change (fun i => same_g v (a i) _) (fun i => same_g v (a i) _) rfl,
    ((Close.const _ _ (pt v Tangent.Y)).dot u).change (fun i => same_q v (a i) _)
      (fun i => same_q v (a i) _) rfl⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

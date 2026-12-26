import Blooming.PanelTranslate
import Blooming.PanelPivotR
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

theorem by_flags (x : Sample) {j k : Flag} (e : j ≠ .guard)
    (m : Pattern.parentFlag j = some k) (p : V) :
    (x.specimen.body.hinge (x.specimen.index j)).act 1 p =
      let a := x.specimen.plane (some j)
      let b := x.specimen.plane (some k)
      turn (vector a b) 1 p +
      move (vector a b) (twist a b (level x j) (level x k)) := by
  have f : x.specimen.body.tree.parent (x.specimen.index j) = x.specimen.face k := by
    rw [x.specimen.table.fixed,Realize.Data.index,Pattern.tree_parent,
      Pattern.parent,ite_eq_right e,m];rfl
  rw [shifted,Solid.hinge,f]
  rfl

theorem by_close {j k : Flag} (e : j ≠ .guard) (m : Pattern.parentFlag j = some k)
    {F G P Q : α → V} {U W Y : V}
    (a : Close ℱ (precision X) (fun i => (X i).specimen.plane (some j)) F U ∧
      Near ℱ (precision X) (fun i => level (X i) j) (fun _ => 0) 0)
    (b : Close ℱ (precision X) (fun i => (X i).specimen.plane (some k)) G W ∧
      Near ℱ (precision X) (fun i => level (X i) k) (fun _ => 0) 0)
    (c : 1+dot U W ≠ 0) (p : Close ℱ (precision X) P Q Y) :
    Close ℱ (precision X)
      (fun i => ((X i).specimen.body.hinge ((X i).specimen.index j)).act 1 (P i))
      (fun i => turn (vector (F i) (G i)) 1 (Q i)) (turn (vector U W) 1 Y) := by
  have t := a.1.rotation b.1 c
  have v := move_bound t (offset_bound a.1 b.1 a.2 b.2 c)
  exact ((t.apply_turn p).add v).change (fun i => (by_flags (X i) e m (P i)).symm)
    (fun _ => add_zero _) (add_zero _)

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

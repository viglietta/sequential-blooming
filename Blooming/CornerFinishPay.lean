import Blooming.CornerFinishSlopes
import Blooming.CornerFinishCarry

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
namespace Chain
open Past (Front sumAt blendAt)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def origin (x : Sample) := x.specimen.node 2
theorem trP (x : Sample) :
    Row x 0 ((body x).plane ((body x).tree.parent (idxP x))) := by
  rw [parentP,(Start.base x).1]
  exact rowH x
theorem trR (x : Sample) :
    Row x (P x) ((body x).plane ((body x).tree.parent (idxR x))) := by
  rw [parentR]
  exact rowP x
theorem trC (x : Sample) :
    Row x (R x) ((body x).plane ((body x).tree.parent (idxC x))) := by
  rw [parentC]
  exact rowR x

theorem idP (x : Sample) :
    Carries ((body x).plane ((body x).tree.parent (idxP x))) id := by
  rw [parentP,(Start.base x).1]
  exact fun _ _ => rfl
theorem idR (x : Sample) :
    Carries ((body x).plane ((body x).tree.parent (idxR x))) (flatP x) := by
  rw [parentR]
  simpa only [Function.id_comp,flatP] using! through (d:=body x) (i:=idxP x) (f:=id) (rowP x).thin (trP x).thin (idP x)
theorem idC (x : Sample) :
    Carries ((body x).plane ((body x).tree.parent (idxC x))) (flatR x) := by
  rw [parentC]
  exact through (d:=body x) (i:=idxR x) (rowR x).thin (trR x).thin (idR x)

theorem payP (o : Bounds x) {y : V} (e : (body x).onFace (idxP x).succ y) :
    deficit (origin x) (flatP x) y ≤ 0 := by
  have a := pay (o:=origin x) (a:=origin x) (d:=body x) (i:=idxP x)
    (rowP x).thin (trP x).thin ((rowP x).aligned (trP x) o.small o.scale) o.p (idP x)
    (Realize.support x.specimen (k:=2) (f:=some .P) (by decide))
    (by rw [parentP]; exact Realize.support x.specimen (k:=2) (f:=none) (by decide)) e
  rw [Function.id_comp] at a
  apply a.trans
  simp [deficit,price,dot]

theorem payR (o : Bounds x) {y : V} (e : (body x).onFace (idxR x).succ y) :
    deficit (origin x) (flatR x) y ≤ 0 := by
  have g : (body x).onFace (idxP x).succ (x.specimen.node 24) :=
    Realize.support x.specimen (k:=24) (f:=some .P) (by decide)
  exact (pay (o:=origin x) (a:=x.specimen.node 24) (d:=body x) (i:=idxR x)
    (rowR x).thin (trR x).thin ((rowR x).aligned (trR x) o.next o.scale) o.r (idR x)
    (Realize.support x.specimen (k:=24) (f:=some .R) (by decide))
    (by rw [parentR]; exact g) e).trans (payP o g)

theorem payC (o : Bounds x) {y : V} (e : (body x).onFace (idxC x).succ y) :
    deficit (origin x) (flatC x) y ≤ 0 := by
  have g : (body x).onFace (idxR x).succ (x.specimen.node 17) :=
    Realize.support x.specimen (k:=17) (f:=some .R) (by decide)
  exact (pay (o:=origin x) (a:=x.specimen.node 17) (d:=body x) (i:=idxC x)
    (rowC o.toOrder).thin (trC x).thin ((rowC o.toOrder).aligned (trC x) o.large o.scale) o.c (idC x)
    (Realize.support x.specimen (k:=17) (f:=some .C) (by decide))
    (by rw [parentC]; exact g) e).trans (payR o g)

end Chain
end Finish
end
end Bloom.Plan.MeshCert

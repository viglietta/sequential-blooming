import Blooming.CornerFinishOrder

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

theorem orthoZ (x : Sample) (j : Flag) :
    dot (sumAt x j) Start.z = 0 := by
  rw [sumAt,dot_swap,dot_plus,dot_right,dot_right,dot_swap _ (Front x),at_front]
  norm_num [Start.z,EmitPlane.Support.fixedC,real,dot]

theorem invisible {j : Flag} (e : j = .P ∨ j = .R)
    (o : dot (sumAt x j) Start.H < 0)
    {y : V} (hy : (body x).onFace (x.specimen.index .Z).succ y) :
    dot ((body x).plane (x.specimen.index j).succ)
      ((body x).lift (x.specimen.index .Z) y) ≤ (body x).offset (x.specimen.index j).succ := by
  let k := x.specimen.index .Z
  let u := sumAt x j
  let z := (body x).plane k.succ
  let b := (body x).plane ((body x).tree.parent k)
  have g : (body x).tree.parent k = number (n:=N x) Pattern.H := by
    unfold k
    erw [x.valid.table.fixed,Data.index,Pattern.tree_parent]
    rfl
  have h : b = Start.H := by unfold b; rw [g,(Start.base x).1]
  have t : dot u (z+b) ≤ 0 := by
    have a : z = dir Start.z := Start.up x
    unfold u
    rw [dot_plus,h,a,dir,dot_right,orthoZ,mul_zero,zero_add]
    exact o.le
  have q : 0 ≤ ((body x).offset ((body x).tree.parent k) - dot b y)/(1+dot z b) :=
    div_nonneg (sub_nonneg.mpr (hy.1 _)) ((body x).adjacent k).le
  have g : dot u ((body x).lift k y) ≤ dot u y := by
    erw [Solid.chord (i:=k) hy,dot_plus,dot_right]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos q t)
  refine le_trans ?_ (hy.1 _)
  change dot ((body x).plane (number (Pattern.label j))) _ ≤
    dot ((body x).plane (number (Pattern.label j))) _
  rw [x.valid.signs.plane_eq,Raw.plane_dot,Raw.plane_dot]
  apply mul_le_mul_of_nonneg_left _ (x.valid.signs.factor_pos _).le
  change dot (real (x.seed.row j).1) _ ≤ dot (real (x.seed.row j).1) _
  rw [(Past.atMix e x).1]
  exact g

end Chain
end Finish
end
end Bloom.Plan.MeshCert

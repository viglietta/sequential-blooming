import Blooming.CornerFinishChain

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

theorem out {d : Solid n} {i : Fin n} {y : V}
    (onPlane : dot (d.plane i.succ) y = d.offset i.succ)
    (within : dot (d.plane (d.tree.parent i)) y ≤ d.offset (d.tree.parent i))
    {t : ℝ} (pos : 0 < t) :
    d.offset i.succ ≤ dot (d.plane i.succ) ((d.hinge i).act t y) ∧
    ((d.hinge i).act 0 y ≠ (d.hinge i).act 1 y →
      d.offset i.succ < dot (d.plane i.succ) ((d.hinge i).act t y)) := by
  rcases within.eq_or_lt with e|h
  · have f := d.fixes i y onPlane e
    exact ⟨by rw [f,onPlane],fun m => (m ((f 0).trans (f 1).symm)).elim⟩
  have z : d.offset i.succ < dot (d.plane i.succ) ((d.hinge i).act t y) := by
    rw [Hinge.act,dot_plus,show (d.hinge i).origin = d.pin i by rfl,d.child]
    exact lt_add_of_pos_right _ (Solid.lift_normal (d.unit _)
      (by rw [dot_minus,onPlane,d.child,sub_self])
      (by rw [dot_minus,d.parent]; exact sub_neg.mpr h) (d.adjacent i) pos)
  exact ⟨z.le,fun _ => z⟩

abbrev idxC (x : Sample) := x.specimen.index .C
abbrev idxR (x : Sample) := x.specimen.index .R
abbrev idxP (x : Sample) := x.specimen.index .P

theorem parentC (x : Sample) : (body x).tree.parent (idxC x) = (idxR x).succ := by
  erw [x.valid.table.fixed,idxC,Data.index,Pattern.tree_parent]
  rfl
theorem parentR (x : Sample) : (body x).tree.parent (idxR x) = (idxP x).succ := by
  erw [x.valid.table.fixed,idxR,Data.index,Pattern.tree_parent]
  rfl
theorem parentP (x : Sample) : (body x).tree.parent (idxP x) = number (n:=N x) Pattern.H := by
  erw [x.valid.table.fixed,idxP,Data.index,Pattern.tree_parent]
  rfl

theorem carryC (o : Order x) {y : V}
    (h : (body x).onFace (idxC x).succ y) :
    dot ((body x).plane (idxR x).succ) ((body x).lift (idxC x) y) =
        (body x).offset (idxR x).succ ∧
    dot ((body x).plane (idxP x).succ) ((body x).lift (idxC x) y) ≤
        (body x).offset (idxP x).succ := by
  let q := (body x).lift (idxC x) y
  have e := (body x).lifts_plane (idxC x) y h.2
  rw [parentC] at e
  refine ⟨e,?_⟩
  have r : form x (R x) q = 0 :=
    (mul_eq_zero.mp ((based x q (j:=.R) (.inr rfl)).symm.trans (sub_eq_zero.mpr e))).resolve_left
      (x.valid.signs.factor_pos _).ne'
  have a : 0 ≤ dot (Front x) q := by
    have u := sub_nonneg.mpr (Solid.lift_out (i:=idxC x) h)
    erw [root] at u
    rw [at_front]
    exact mul_nonneg o.scale.le (nonneg_of_mul_nonneg_right u (x.valid.signs.factor_pos _))
  have u := (after_C o a r).2
  apply sub_nonpos.mp
  erw [based _ _ (j:=.P) (.inl rfl)]
  exact mul_nonpos_of_nonneg_of_nonpos (x.valid.signs.factor_pos _).le u

theorem carryR (o : Order x) {y : V}
    (r : dot ((body x).plane (idxR x).succ) y = (body x).offset (idxR x).succ)
    (p : dot ((body x).plane (idxP x).succ) y ≤ (body x).offset (idxP x).succ) :
    dot ((body x).plane (idxP x).succ) ((body x).lift (idxR x) y) =
        (body x).offset (idxP x).succ ∧
    dot ((body x).plane (number Pattern.H)) ((body x).lift (idxR x) y) ≤
        (body x).offset (number Pattern.H) := by
  let q := (body x).lift (idxR x) y
  have e := (body x).lifts_plane (idxR x) y r
  rw [parentR] at e
  refine ⟨e,?_⟩
  have a : 0 ≤ form x (R x) q := by
    have u := sub_nonneg.mpr (out (i:=idxR x) r (by rw [parentR];exact p) one_pos).1
    erw [based _ _ (j:=.R) (.inr rfl)] at u
    exact nonneg_of_mul_nonneg_right u (x.valid.signs.factor_pos _)
  have t : form x (P x) q = 0 :=
    (mul_eq_zero.mp ((based x q (j:=.P) (.inl rfl)).symm.trans (sub_eq_zero.mpr e))).resolve_left
      (x.valid.signs.factor_pos _).ne'
  rw [(Start.base x).1,(Start.base x).2]
  exact (after_R o a t).trans
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (positive x).le) o.small.le) (o.small.trans o.next).le)

end Chain
end Finish
end
end Bloom.Plan.MeshCert

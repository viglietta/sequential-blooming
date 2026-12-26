import Blooming.CornerStartSeparate
import Blooming.CornerStartControl

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Pattern Target Filter Topology
open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (Axes Window)
open Realize (mag_nn mag_add mag_sub)
open Spatial.Branch (drift finish)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample}

namespace Start

variable {x : Sample}
open Angular.Fan (normal endNormal)

theorem classify {j : Fin (N x + 17)} (h : idxQ x ∈ (body x).tree.path j)
    (e : j ≠ (idxQ x).succ) :
    j = (idxW x).succ ∨ ∃ i : Fin (N x), j = number (Pattern.panel i) := by
  let f := face (n:=N x) j
  have q : number f = j := number_face _
  rw [←q] at h e ⊢
  rw [x.valid.table.fixed,tree_path] at h
  clear q
  generalize f = g at h e ⊢
  cases g with
  | none => simp [route] at h
  | some s =>
    cases s with
    | inr i => exact .inr ⟨i,rfl⟩
    | inl g =>
      cases g
      case Q => exact (e rfl).elim
      case guard => exact .inl rfl
      all_goals simp [route,fixedRoute,idxQ] at h

theorem Control.carried (b : Control x) {j : Fin (N x+17)} (m : idxQ x ∈ (body x).tree.path j)
    (e : j ≠ (idxQ x).succ) {y : V} (h : (body x).onFace j y) :
    Tube x ((body x).before (idxW x) j y) ∧
      Near x (real ((raw x).normal (face j))) := by
  rcases classify (x:=x) m e with rfl|⟨i,rfl⟩
  · have a : face (idxW x).succ = (W:Face (N x)) := face_number W
    rw [a,Solid.before,ite_eq_left rfl]
    exact ⟨b.after h,b.toThin.near_w⟩
  · have e : number (Pattern.panel i) ≠ (idxW x).succ := by
      intro r
      change (idx (.inr i)).succ = (idx (.inl Flag.guard : Pattern.Hinge (N x))).succ at r
      cases idx_eq.mp (Fin.succ_inj.mp r)
    rw [Solid.before,ite_eq_right e,face_number]
    exact ⟨panel_tube i h,near_panel x (i.val+1) i.isLt⟩

theorem Control.low_all (b : Control x) (j : Fin (N x+17)) (m : idxQ x ∈ (body x).tree.path j)
    (y : V) (h : (body x).onFace j y) :
    0 ≤ dot (u x) ((body x).before (idxW x) j y - corner x) := by
  by_cases e : j = (idxQ x).succ
  · subst j
    have k : (idxQ x).succ ≠ (idxW x).succ := by
      intro t
      cases idx_eq.mp (Fin.succ_inj.mp t)
    rw [Solid.before,ite_eq_right k]
    exact b.dual.q_band h
  exact b.low (b.carried m e h).1

theorem Control.leave (b : Control x) (j : Fin (N x+17)) (m : idxQ x ∈ (body x).tree.path j)
    (e : j ≠ (idxQ x).succ) (y : V) (h : (body x).onFace j y) (t : Time) (p : 0 < t.val) :
    (body x).offset j < dot ((body x).plane j)
      (((body x).hinge (idxQ x)).act t.val ((body x).before (idxW x) j y)) := by
  obtain ⟨a,c⟩ := b.carried m e h
  have out : (body x).offset j ≤ dot ((body x).plane j) ((body x).before (idxW x) j y) := by
    unfold Solid.before
    split
    next e =>
      subst j
      exact Solid.lift_out (i:=idxW x) h
    exact h.2.ge
  apply out.trans_lt
  change dot ((raw x).plane (face j)) _ < dot ((raw x).plane (face j)) _
  rw [Raw.plane_dot,Raw.plane_dot]
  exact mul_lt_mul_of_pos_left (a.out b.toThin c t p) (x.valid.signs.factor_pos _)

end Start
end
end Bloom.Plan.MeshCert

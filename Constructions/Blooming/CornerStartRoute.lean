import Blooming.CornerStartBranch
import Blooming.CornerStartSecond
import Blooming.StartRoute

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

theorem terminal (x : Sample) {j : Pattern.Hinge (N x)} (h : some j ∈ leaves (N x)) :
    (body x).Terminal (idx j) := by
  apply Solid.terminal_of_leaf
  exact (x.valid.signs.shape.seven_leaves.2.2 (some j)).mpr h

set_option maxHeartbeats 1200000 in
theorem Control.strict (b : Control x) :
    Route.Turns (register x.input) (body x).motion.Strict
      (Route.foldedBits (register x.input)) Route.first Route.pre := by
  have hz : (body x).Terminal (idxZ x) := terminal x (j:=.inl .Z) (by simp [leaves])
  have hw : (body x).Terminal (idxW x) := terminal x (j:=.inl .guard) (by simp [leaves,W])
  have ne : idxZ x ≠ idxW x := by intro e; cases idx_eq.mp e
  apply (Route.pre_iff _ _).mpr
  refine ⟨Solid.first_turn hz,Solid.second_turn hz hw ne (fun _ h => b.second h),?_⟩
  obtain ⟨_,e⟩ := b.toThin.axisU
  apply Solid.two_branch hz hw ne (q:=idxQ x) (by intro h; cases idx_eq.mp h)
    (by intro h; cases idx_eq.mp h) _ _ e (p:=corner x)
  · exact fun _ h => b.dual.above h
  · exact b.low_all
  · exact b.leave
  · change idxQ x ∉ (Pattern.tree _).path (number (Pattern.label .Z))
    simp [tree_path,route,Pattern.label,fixedRoute,idxQ]
  · change idxQ x ∈ (Pattern.tree _).path (number W)
    simp [tree_path,route,W,spine,fixedRoute,idxQ]

end Start
end
end Bloom.Plan.MeshCert

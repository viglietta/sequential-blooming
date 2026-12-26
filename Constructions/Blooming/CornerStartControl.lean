import Blooming.CornerStartDual
import Blooming.CornerStartCarry
import Blooming.CornerStartTube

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

structure Control (x : Sample) extends Thin x where
  radius : ∀ y, (body x).contains y → mag y ≤ 15000
  travel : Realize.budget (body x) x.specimen.tail ≤ 1/15001
  dual : Dual (s x) (u x)
  radial : dot z (r x) < -2
  depth : dot z (d x) < 0
  height : 0 < dot z (s x)
  close : mag (u x - r x) ≤ 1/100
  anchor : mag (corner x) ≤ 1

theorem Control.low (b : Control x) {y : V} (h : Tube x y) :
    0 ≤ dot (u x) (y - corner x) := by
  have g := (abs_le.mp (dot_bound b.close h.bound)).1
  have q := (abs_le.mp (dot_bound b.close b.anchor)).2
  have e := (abs_le.mp (dot_bound (axes x).1 b.anchor)).2
  rw [dot_swap,dot_minus,dot_swap y,dot_swap y] at g
  rw [dot_swap,dot_minus,dot_swap (corner x),dot_swap (corner x)] at q
  rw [dot_minus]
  linarith only [g,q,e,h.radial]

theorem guard_cost (x : Sample) :
    Realize.cost ((body x).hinge (idxW x)) ≤ Realize.budget (body x) x.specimen.tail := by
  let l := (Pattern.segment (n:=N x) (N x) le_rfl).map idx
  have a : 0 ≤ Realize.budget (body x) l := by
    unfold Realize.budget
    apply List.sum_nonneg
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact mul_nonneg (mul_nonneg (by norm_num) (mag_nn _)) (add_nonneg zero_le_one (mag_nn _))
  have t : x.specimen.tail = l ++ [idxW x] := by
    unfold Realize.Data.tail
    rw [List.map_append,List.map_singleton]
    rfl
  rw [t,Realize.budget,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
  exact le_add_of_nonneg_left a

theorem Control.shift (b : Control x) {y : V} (h : Guard x y) (t : Time) :
    mag (((body x).hinge (idxW x)).act t.val y - y) ≤ 1 := by
  apply (Realize.hinge_motion ..).trans
  have k := (guard_cost x).trans b.travel
  exact (mul_le_mul k (add_le_add_right (b.radius y h.1) 1)
    (add_nonneg zero_le_one (mag_nn _)) (by norm_num)).trans (by norm_num)

theorem Control.after (b : Control x) {y : V} (h : Guard x y) : Tube x (raised x y) := by
  have m : mag (raised x y-y) ≤ 1 := b.shift h time.finish
  have e := (abs_le.mp (dot_bound (axes x).1 m)).1
  rw [dot_minus] at e
  have t : 792 ≤ dot (r x) (raised x y) := by linarith only [h.radial,e]
  refine tube ((by norm_num : (788:ℝ) ≤ 792).trans t) (h.inward b.toThin) ?_ ?_
  · rw [h.graphHeight]
    exact graphUpper _ t
  · have g := mag_add (raised x y-y) y
    rw [sub_add_cancel] at g
    linarith only [g,m,b.radius y h.1]

end Start
end
end Bloom.Plan.MeshCert

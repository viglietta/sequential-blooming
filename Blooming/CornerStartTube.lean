import Blooming.CornerStartForms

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

structure Tube (x : Sample) (y : V) : Prop where
  radial : 788 ≤ dot (r x) y
  depth : 0 ≤ dot (d x) y
  low : -dot (d x) y ≤ dot (s x) y
  high : dot (s x) y ≤ dot (d x) y/10
  bound : mag y ≤ 15001

variable {y : V}

theorem tube (a : 788 ≤ dot (r x) y)
    (b : 0 ≤ dot (d x) y + x.slope * dot (s x) y)
    (g : dot (s x) y ≤ x.fan.mass * dot (d x) y) (l : mag y ≤ 15001) :
    Tube x y := by
  have m : 0 ≤ x.fan.mass := x.fan.mass_nonneg
  have u : 1 ≤ x.slope := Past.width x.profile.window
  have t : x.fan.mass ≤ 1/10 := by
    change x.profile.ordered.frame.mass ≤ _
    linarith only [x.profile.small.budget,x.profile.small.one]
  have q : 0 ≤ dot (d x) y := by
    by_contra! v
    have h := g.trans (mul_nonpos_of_nonneg_of_nonpos m v.le)
    linarith only [v,b,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans u) h]
  refine ⟨a,q,?_,?_,l⟩
  · rcases le_total 0 (dot (s x) y) with e|e
    · linarith only [q,e]
    · linarith only [b,mul_le_mul_of_nonpos_right u e]
  · linarith only [g,mul_le_mul_of_nonneg_right t q]

theorem panel_tube (i : Fin (N x)) (h : (body x).onFace (number (Pattern.panel i)) y) :
    Tube x y := by
  have m : (body x).onFace (number (F (i.val+1) i.isLt)) y := h
  have f := (graph x).feasible x.valid.signs h.1
  have p := (graph x).coords x.valid.signs x.profile.small _ i.isLt (Nat.succ_pos _) m
  have q := (graph x).radius x.valid.signs x.profile.window.sound x.profile.small
    _ i.isLt (Nat.succ_pos _) m
  apply tube
  · rw [dot_swap];exact p.1.1.le
  · rw [dot_swap,dot_swap (s x)];exact f.side
  · rw [dot_swap,dot_swap (d x)]
    exact le_trans (show dot y (s x) ≤ 0 from f.data 0 (Nat.zero_le _))
      (mul_nonneg x.fan.mass_nonneg p.2.1.1)
  · linarith only [q]

theorem Tube.out (a : Tube x y) (b : Thin x) {n : V} (e : Near x n) (t : Time)
    (pos : 0 < t.val) :
    dot n y < dot n (((body x).hinge (idxQ x)).act t.val y) := by
  have p₀ : dot (r x) (x.ptAt 26) = 750 ∧ dot (d x) (x.ptAt 26) = 0 ∧
      dot (s x) (x.ptAt 26) = 0 := by
    change dot (r x) (x.specimen.node 26) = _ ∧ dot (d x) (x.specimen.node 26) = _ ∧
      dot (s x) (x.specimen.node 26) = _
    rw [x.corner26]
    have g := fromChart x.axes x.profile.window.sound.det ⟨750,0,0⟩
    exact ⟨congrArg Mesh.Frame.Point.r g,congrArg Mesh.Frame.Point.d g,congrArg Mesh.Frame.Point.h g⟩
  have l : dot (d x) y < dot (w x) (y-x.ptAt 26) := by
    rw [dot_minus,dot_swap (w x) y,dot_swap (w x),w,dot_plus,dot_right,
      dot_swap y (d x),dot_swap y (r x),dot_plus,dot_right,
      dot_swap (x.ptAt 26) (d x),dot_swap (x.ptAt 26) (r x),
      p₀.1,p₀.2.1]
    linarith only [mul_pos (positive x) (show 0 < dot (r x) y-750 by linarith only [a.radial])]
  obtain ⟨p,q⟩ := e.raise b (a.depth.trans_lt l) (by
    rw [dot_minus (s x),p₀.2.2,sub_zero]
    constructor <;> linarith only [l,a.low,a.high])
  have m := Branch.progress (magQ x) (magI x) (lt_of_lt_of_le (by norm_num) b.tilt) p q pos t.property.2
  have eq : ((body x).hinge (idxQ x)).act t.val y =
      x.ptAt 26 + turn ((body x).hinge (idxQ x)).w t.val (y-x.ptAt 26) :=
    x.specimen.at_fan (fun _ => t.val) .Q (.inr rfl) y
  rw [eq,axis,dot_plus]
  rw [dot_minus n] at m
  exact sub_lt_iff_lt_add'.mp m

end Start
end
end Bloom.Plan.MeshCert

import Blooming.CornerFinishPlanar
import Blooming.CornerFinishExit
import Blooming.PanelWalls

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
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Wall
open Spatial.Panel (place place_inj place_step Strip)
open Spatial.Panel.Strip (member wall base launch release middle capNormal up)
variable {d : Solid (n+16)} {a : Strip d} {u : Setting (n+16)}

theorem facing (b : a.OpenSide) :
    dot (d.plane (wall n)) (d.plane (base n) + d.plane (middle n)) < 0 := by
  obtain ⟨c,q,g,w⟩ := b.shape
  have bound : c*(-a.splitNormal.2.1) - a.splitNormal.2.2*q ≤ 29/100 :=
    w.factors.2.1
  rw [dot_plus,←a.axes.scalar (d.plane (wall n)) (d.plane (base n)),
    ←a.axes.scalar (d.plane (wall n)) (d.plane (middle n)),a.straight,g]
  change dot (capNormal c q) up + dot (capNormal c q) a.splitNormal < 0
  simp only [dot,capNormal,up]
  linarith only [bound,w.right.1]

theorem front (b : a.OpenSide) {y : V} (h : d.onFace (base n) y) :
    dot (d.plane (d.tree.parent (release n))) (d.lift (launch n) y) ≤
      d.offset (d.tree.parent (release n)) := by
  have m : d.onFace (launch n).succ y := h
  have p := div_nonneg (sub_nonneg.mpr (h.1 (d.tree.parent (launch n))))
    (d.adjacent (launch n)).le
  rw [Solid.chord m,dot_plus,dot_right]
  apply le_trans _ (h.1 _)
  apply add_le_of_nonpos_right
  apply mul_nonpos_of_nonneg_of_nonpos p
  rw [a.release_parent,a.launch_parent]
  exact (facing b).le

theorem position (a : Strip d) (op : u (launch n) = time.finish)
    {y : d.Point} (q : y.face = base n) (t : Time) :
    loc u (release n) y t = place d u (wall n)
      ((d.hinge (release n)).act t.val (d.lift (launch n) y.p)) := by
  let r := put u (release n) t
  have b : r (launch n) = time.finish := by
    have off : launch n ≠ release n := fun e => by cases idx_eq.mp e
    simp [r,put,off,op]
  have z : r (release n) = t := by simp [r,put]
  change place d r y.face y.p = _
  rw [q,Panel.Strip.about_at a _ b,Panel.Strip.about,z]
  have m := d.tree.prior (release n)
  rw [a.release_parent] at m
  exact outside u _ m _ t

theorem clear (b : a.OpenSide) (op : u (launch n) = time.finish)
    {y z : d.Point} (m : Panel.Strip.member y.face) (e : z.face = wall n)
    (mov : Moves u (release n) y) (still : release n ∉ d.tree.path z.face)
    (t : Time) (pos : 0 < t.val) :
    loc u (release n) y t ≠ d.motion.place u z := by
  by_cases h : y.face = base n
  · have q := position a op h
    have off : (d.hinge (release n)).act 0 (d.lift (launch n) y.p) ≠
        (d.hinge (release n)).act 1 (d.lift (launch n) y.p) := by
      intro g
      apply mov
      rw [q,q,show time.start.val = 0 from rfl,show time.finish.val = 1 from rfl,g]
    have l : d.onFace (base n) y.p := h ▸ y.mem
    have f := d.lifts_plane (launch n) _ l.2
    rw [a.launch_parent] at f
    have g := (Chain.out (i:=release n) f (front b l) pos).2 off
    intro hit
    change loc u (release n) y t = place d u z.face z.p at hit
    rw [q,e] at hit
    exact g.not_ge ((congrArg (dot (d.plane (release n).succ))
      (place_inj _ _ _ hit)).trans_le (z.mem.1 _))
  rw [←stationary _ _ still t]
  have q : put u (release n) t (launch n) = time.finish := by
    have off : launch n ≠ release n := fun e => by cases idx_eq.mp e
    simp [put,off,op]
  exact b.toJoint.clearance.avoid _ m h y.mem q (.inr e) z.mem

end Wall
end Finish
end
end Bloom.Plan.MeshCert

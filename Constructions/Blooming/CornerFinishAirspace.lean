import Blooming.CornerFinishAir
import Blooming.CornerStartSeparate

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

namespace PostA
set_option maxHeartbeats 1000000

theorem positive_half {f : Time → ℝ} (q : Quad f) (a : 0 ≤ f time.start)
    (b : 0 < 4*f Piece.first.mid-f time.start-f Piece.first.right)
    (c : 0 < f Piece.first.right) (t : Time) (pos : 0 < t.val) (u : t.val ≤ 1/2) :
    0 < f t := by
  have e : (1/2:ℝ)^2*f t =
      (1/2-t.val)^2*f time.start +
      (1/2-t.val)*t.val*(4*f Piece.first.mid-f time.start-f Piece.first.right) +
      t.val^2*f Piece.first.right := by
    obtain ⟨_,_,_,r⟩ := q
    simp only [r,Piece.mid]
    have t : time.start.val = 0 := rfl
    have z : Piece.first.left.val = 0 := rfl
    have v : Piece.first.right.val = 1/2 := rfl
    rw [t,z,v]
    ring
  have r := sub_nonneg.mpr u
  apply pos_of_mul_pos_right (a:=(1/2:ℝ)^2) _ (sq_nonneg _)
  rw [e]
  positivity

theorem lift_off {p : Pose x} (g : Set x state p)
    {y : (body x).Point} (m : mark x y = some .a) :
    0 ≤ upper.real.val (loc (time.rest p) (x.specimen.index .A) y time.start) := by
  have a := eq_face .a (by decide) m
  have e : loc (time.rest p) (x.specimen.index .A) y time.start = y.p := by
    change (body x).world _ y.face _ = _
    rw [a]
    have q := x.specimen.on_route _ _ (clocked g .A time.start) .a (by decide) y.p
    refine q.trans ?_
    change (x.specimen.body.hinge (x.specimen.index .A)).act 0
      ((x.specimen.body.hinge (x.specimen.index .G)).act 0
        ((x.specimen.body.hinge (x.specimen.index .a)).act 0 y.p)) = _
    rw [Hinge.initial,Hinge.initial,Hinge.initial]
  rw [e]
  have h := y.mem.1 (number (n:=N x) Pattern.H)
  erw [(Start.base x).1,(Start.base x).2] at h
  norm_num [Start.H,dot] at h
  norm_num [upper,Half.val,Code.Cut.real,dot]
  exact h

theorem grounded {p : Pose x} (g : Set x state p)
    {y : (body x).Point} (m : mark x y = none ∨ mark x y = some .B) (t : Time) :
    upper.real.val (loc (time.rest p) (x.specimen.index .A) y t) = 0 := by
  have e : dot Start.H (loc (time.rest p) (x.specimen.index .A) y t) = 0 := by
    rcases m with a|a
    · have z : y.face = number (n:=N x) Pattern.H := eq_parent _ (by decide) a
      have h := y.mem.2
      erw [z,(Start.base x).1,(Start.base x).2] at h
      change dot _ ((body x).action.place _ ((body x).tree.path y.face) _) = 0
      erw [z,x.valid.table.fixed,tree_path]
      exact h
    have z : y.face = (x.specimen.index .B).succ := eq_face .B (by decide) a
    have h := (body x).lifts_plane (x.specimen.index .B) y.p (z ▸ y.mem.2)
    have b : (body x).tree.parent (x.specimen.index .B) = number (n:=N x) Pattern.H := by
      erw [x.valid.table.fixed,Data.index,Pattern.tree_parent]
      rfl
    erw [b,(Start.base x).1,(Start.base x).2] at h
    have q : loc (time.rest p) (x.specimen.index .A) y t =
        ((body x).hinge (x.specimen.index .B)).act 1 y.p := by
      change (body x).world _ y.face _ = _
      rw [z]
      exact x.specimen.on_route _ _ (clocked g .A t) .B (by decide) y.p
    rw [q]
    exact h
  norm_num [Start.H,dot] at e
  norm_num [upper,Half.val,Code.Cut.real,dot]
  exact e

end PostA
end Finish
end
end Bloom.Plan.MeshCert

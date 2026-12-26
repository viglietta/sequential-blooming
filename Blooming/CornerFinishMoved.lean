import Blooming.CornerFinishRoof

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

theorem moved (o : Bounds x) {p : Pose x} (q : Set x PostA.state p)
    {y : (body x).Point} (b : mark x y = some .A)
    (u : Moves (time.rest p) (idxA x) y) (t : Time) :
    0 < dot tilt (loc (time.rest p) (idxA x) y t-origin x) := by
  have f : y.face = (idxA x).succ := eq_face _ (by decide) b
  have e (r : Time) : loc (time.rest p) (idxA x) y r =
      ((body x).hinge (idxA x)).act r.val y.p := by
    change (body x).world _ y.face y.p = _
    rw [f]
    exact x.specimen.on_route _ _ (clocked q .A r) .A (by decide) _
  have a : (body x).onFace (idxA x).succ y.p := f ▸ y.mem
  have j : dot roof (y.p-origin x) = 0 := by
    rw [dot_minus,←roofA x,Start.onRaw (x:=x) (j:=Pattern.label .A) a,Start.onRaw (x:=x) (j:=Pattern.label .A) (originA x),sub_self]
  have low : 0 < (y.p-origin x).2.1 := by
    have g := y.mem.1 ((body x).tree.parent (idxA x))
    rcases g.eq_or_lt with g|g
    · exfalso
      apply u
      rw [e,e,(body x).fixes _ _ a.2 g,(body x).fixes _ _ a.2 g]
    have h := (originH x).2
    erw [parentA,(Start.base x).1] at h g
    have hp := (sub_neg.mpr (g.trans_eq h.symm))
    rw [←dot_minus] at hp
    norm_num [Start.H,dot] at hp
    exact sub_pos.mpr hp
  have c : dot (unitF x .P) (y.p-origin x) ≤ 0 := by
    change dot ((body x).plane (idxP x).succ) _ ≤ 0
    rw [dot_minus,(originP x).2]
    exact sub_nonpos.mpr (y.mem.1 _)
  rw [e]
  apply clear_tilt j low (above o.high j c low) _ (highA x y.p _)
  have h := ((body x).hinge (idxA x)).distance t.val y.p (origin x)
  rw [(body x).fixes _ _ (originA x).2 (originH x).2] at h
  exact h

end Chain
end Finish
end
end Bloom.Plan.MeshCert

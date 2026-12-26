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

theorem frozen (o : Bounds x) {p : Pose x} (q : Set x PostA.state p)
    {y : (body x).Point} (b : mark x y = some .P ∨ mark x y = some .R ∨ mark x y = some .C)
    (t : Time) :
    dot tilt (loc (time.rest p) (idxA x) y t-origin x) ≤ 0 := by
  have move (j : Flag) (h : j ≠ .Q) (g : j ≠ .guard) (m : mark x y = some j) :
      loc (time.rest p) (idxA x) y t =
        x.specimen.follow (pulse PostA.state .A t.val) (fixedRoute j) y.p := by
    change (body x).world _ y.face y.p = _
    rw [eq_face j h m]
    exact x.specimen.on_route _ _ (clocked q .A t) j g _
  have clear {f : V → V} (a : deficit (origin x) f y.p ≤ 0) :
      dot tilt (f y.p-origin x) ≤ 0 := by
    rw [deficit,project] at a
    linarith only [a,cap x y.mem.1]
  rcases b with b|b|b
  · have a : y.face = (idxP x).succ := eq_face _ (by decide) b
    have e : loc (time.rest p) (idxA x) y t = flatP x y.p := by
      refine (move .P (by decide) (by decide) b).trans ?_
      simp only [Data.follow,fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,
        flatP,idxP,Solid.lift]
      rw [show pulse PostA.state .A t.val .P = 1 from rfl]
      rfl
    rw [e]
    exact clear (payP o (y:=y.p) (a ▸ y.mem))
  · have a : y.face = (idxR x).succ := eq_face _ (by decide) b
    have e : loc (time.rest p) (idxA x) y t = flatR x y.p := by
      refine (move .R (by decide) (by decide) b).trans ?_
      simp only [Data.follow,fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,
        flatR,idxR,flatP,idxP,Function.comp_apply,Solid.lift]
      rw [show pulse PostA.state .A t.val .P = 1 from rfl,
        show pulse PostA.state .A t.val .R = 1 from rfl]
      rfl
    rw [e]
    exact clear (payR o (y:=y.p) (a ▸ y.mem))
  · have a : y.face = (idxC x).succ := eq_face _ (by decide) b
    have e : loc (time.rest p) (idxA x) y t = flatC x y.p := by
      refine (move .C (by decide) (by decide) b).trans ?_
      simp only [Data.follow,fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,
        flatC,idxC,flatR,idxR,flatP,idxP,Function.comp_apply,Solid.lift]
      rw [show pulse PostA.state .A t.val .P = 1 from rfl,
        show pulse PostA.state .A t.val .R = 1 from rfl,
        show pulse PostA.state .A t.val .C = 1 from rfl]
      rfl
    rw [e]
    exact clear (payC o (y:=y.p) (a ▸ y.mem))

end Chain
end Finish
end
end Bloom.Plan.MeshCert

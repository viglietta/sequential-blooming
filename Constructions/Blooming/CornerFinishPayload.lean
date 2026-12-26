import Blooming.CornerFinishExit
import Blooming.CornerFinishShadow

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

def Ready (x : Sample) (p : Pose x) (y : (body x).Point) :=
  ∃ q : V, dot ((body x).plane (idxP x).succ) q = (body x).offset (idxP x).succ ∧
    dot ((body x).plane ((body x).tree.parent (idxP x))) q ≤
      (body x).offset ((body x).tree.parent (idxP x)) ∧
    ∀ t : Time, loc (time.rest p) (idxP x) y t = ((body x).hinge (idxP x)).act t.val q

theorem payload (o : Order x) {p : Pose x} (q : Set x PostP.state p)
    {y : (body x).Point} (b : mark x y = some .P ∨ mark x y = some .R ∨ mark x y = some .C) :
    Ready x p y := by
  have move (j : Flag) (h : j ≠ .Q) (g : j ≠ .guard) (m : mark x y = some j)
      (t : Time) :
      loc (time.rest p) (idxP x) y t =
        x.specimen.follow (pulse PostP.state .P t.val) (fixedRoute j) y.p := by
    change (body x).world _ y.face y.p = _
    rw [eq_face j h m]
    exact x.specimen.on_route _ _ (clocked q .P t) j g _
  rcases b with b|b|b
  · have f : y.face = (idxP x).succ := eq_face _ (by decide) b
    exact ⟨y.p, f ▸ y.mem.2,y.mem.1 _,move .P (by decide) (by decide) b⟩
  · have f : y.face = (idxR x).succ := eq_face _ (by decide) b
    obtain ⟨a,c⟩ := carryR o (y:=y.p) (f ▸ y.mem.2) (y.mem.1 _)
    refine ⟨(body x).lift (idxR x) y.p,a,by rw [parentP];exact c,?_⟩
    intro t
    refine (move .R (by decide) (by decide) b t).trans ?_
    simp only [Data.follow,fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,Solid.lift,idxP,idxR]
    rw [show pulse PostP.state .P t.val .P = t.val from rfl,
      show pulse PostP.state .P t.val .R = 1 from rfl]
    rfl
  · have f : y.face = (idxC x).succ := eq_face _ (by decide) b
    obtain ⟨a,c⟩ := carryC o (y:=y.p) (f ▸ y.mem)
    obtain ⟨e,i⟩ := carryR o a c
    refine ⟨(body x).lift (idxR x) ((body x).lift (idxC x) y.p),e,by rw [parentP];exact i,?_⟩
    intro t
    refine (move .C (by decide) (by decide) b t).trans ?_
    simp only [Data.follow,fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,Solid.lift,idxP,idxR,idxC]
    rw [show pulse PostP.state .P t.val .P = t.val from rfl,
      show pulse PostP.state .P t.val .R = 1 from rfl,show pulse PostP.state .P t.val .C = 1 from rfl]
    rfl

theorem still {p : Pose x} (q : Set x PostP.state p) (o : Order x)
    {y : (body x).Point} (b : mark x y = none ∨ mark x y = some .A ∨ mark x y = some .Z) :
    dot ((body x).plane (idxP x).succ) ((body x).motion.place (time.rest p) y) ≤
      (body x).offset (idxP x).succ := by
  have e (g : Flag) (l : g ≠ .Q) (a : mark x y = some g) (t : fixedRoute g = [g]) :
      (body x).motion.place (time.rest p) y = ((body x).hinge (x.specimen.index g)).act
        (if PostP.state g then 1 else 0) y.p := by
    change (body x).action.place _ ((body x).tree.path y.face) _ = _
    have r : g ≠ .guard := by
      intro h
      subst g
      have z : kind (face (n:=N x) y.face) = some .guard := a
      generalize face (n:=N x) y.face = u at z
      rcases u with _|⟨f|j⟩
      · cases z
      · cases f <;> simp [kind] at z
      cases z
    erw [eq_face g l a,x.valid.table.fixed,tree_path]
    rw [Pattern.label,route,ite_eq_right r,t]
    change ((body x).hinge (x.specimen.index g)).act
      (time.rest p (x.specimen.index g)).val _ = _
    simp only [Clock.rest,status x q]
    cases PostP.state g <;> rfl
  rcases b with b|b|b
  · change dot _ ((body x).action.place _ ((body x).tree.path y.face) _) ≤ _
    erw [eq_parent _ (by decide) b,x.valid.table.fixed,tree_path]
    exact y.mem.1 _
  · rw [e .A (by decide) b rfl,show (if PostP.state .A then (1:ℝ) else 0) = 0 from rfl,
      Hinge.initial]
    exact y.mem.1 _
  rw [e .Z (by decide) b rfl]
  have f : y.face = (x.specimen.index .Z).succ := eq_face _ (by decide) b
  exact invisible (j:=.P) (.inl rfl) o.points (y:=y.p) (f ▸ y.mem)

end Chain
end Finish
end
end Bloom.Plan.MeshCert

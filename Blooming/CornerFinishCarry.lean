import Blooming.CornerFinishFrame
import Blooming.CornerFinishExit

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

def Carries (u : V) (f : V → V) := ∀ a b, price Start.H (f a-f b) = price u (a-b)
def deficit (o : V) (f : V → V) (y : V) :=
  2*price Start.H (f y-o)-505*229*dot roof (y-o)

theorem price_diff (a y z : V) : price a (y-z) = price a y-price a z := by
  rw [price,dot_minus,dot_minus,price,price]
  ring

variable {d : Solid n} {i : Fin n} {f : V → V} {a b o y : V}

theorem through (p : Thin (d.plane i.succ)) (q : Thin (d.plane (d.tree.parent i)))
    (h : Carries (d.plane (d.tree.parent i)) f) :
    Carries (d.plane i.succ) (f ∘ d.lift i) := by
  intro a b
  rw [Function.comp_apply,Function.comp_apply,h,Solid.lift,Solid.lift,
    Hinge.act,Hinge.act,add_sub_add_left_eq_sub]
  have e (w x z : V) : turn w 1 (x-z) = turn w 1 x-turn w 1 z := by
    symm
    apply sub_eq_of_eq_add'
    rw [←turn_plus,add_sub_cancel]
  rw [← e,sub_sub_sub_cancel_right]
  exact invariant p q (d.unit _) (d.unit _) (d.adjacent _) _

theorem pay (p : Thin (d.plane i.succ)) (q : Thin (d.plane (d.tree.parent i)))
    (c : dot (d.plane (d.tree.parent i)) (edge (d.plane i.succ)) < 0)
    (t : Tilt (d.plane i.succ)) (h : Carries (d.plane (d.tree.parent i)) f)
    (m : d.onFace i.succ a) (n : d.onFace (d.tree.parent i) a)
    (e : d.onFace i.succ y) :
    deficit o (f ∘ d.lift i) y ≤ deficit o f a := by
  have u : dot (d.plane i.succ) (y-a) = 0 := by rw [dot_minus,e.2,m.2,sub_self]
  have w : dot (d.plane (d.tree.parent i)) (y-a) ≤ 0 := by
    rw [dot_minus,n.2]; exact sub_nonpos.mpr (e.1 _)
  have g := gain p q (d.unit _) c t u w
  rw [← through p q h y a] at g
  have b : (f ∘ d.lift i) a = f a := congrArg f (d.fixes _ _ m.2 n.2 1)
  rw [b,price_diff,dot_minus] at g
  rw [deficit,deficit,price_diff,price_diff,dot_minus,dot_minus]
  linarith only [g]

def flatP (x : Sample) := (body x).lift (idxP x)
def flatR (x : Sample) := flatP x ∘ (body x).lift (idxR x)
def flatC (x : Sample) := flatR x ∘ (body x).lift (idxC x)

end Chain
end Finish
end
end Bloom.Plan.MeshCert

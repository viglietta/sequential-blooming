import Blooming.PanelScore
namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Spatial.Panel.Strip Pattern
open Angular.Fan (Axes)
open Trace (Flag)
open Filter Topology
open Realize (members)
open Cert.Ref (bounds)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point} {X : α → Sample}
open Cert.Ref
open Compact.Emit (register)

namespace Contact
variable {x : Sample} {s : Fin (x.specimen.n+16) → Time}
open Realize.Skyline (TestPath)
open Cert.Ref.Panel (delta eval)

section
variable {n : Nat} (d : Solid n) (u : Fin n → Time)
theorem paired (f : Fin (n+1)) (x y z w : V) :
    dot (d.world u f x - d.world u f y) (d.world u f z - d.world u f w) =
      dot (x-y) (z-w) := by
  unfold Solid.world
  induction d.tree.path f with
  | nil => rfl
  | cons i l ih =>
    change dot ((d.hinge i).act (u i).val (d.action.place u l x) -
        (d.hinge i).act (u i).val (d.action.place u l y))
      ((d.hinge i).act (u i).val (d.action.place u l z) -
        (d.hinge i).act (u i).val (d.action.place u l w)) = _
    simp only [Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,dot_turn]
    exact ih

def normalAt (f : Fin (n+1)) := d.world u f (d.plane f) - d.world u f 0
def checkAt (f : Fin (n+1)) (p : V) := dot (normalAt d u f) (p - d.world u f 0) - d.offset f

theorem at_image (f g : Fin (n+1)) (p : V) :
    checkAt d u g (d.world u f p) = d.signed u f g p := by
  unfold checkAt normalAt
  rw [← d.common u f g p,paired,sub_zero,sub_zero]
  rfl

theorem at_face (g : Fin (n+1)) {p : V} (e : d.onFace g p) :
    checkAt d u g (d.world u g p) = 0 := by
  unfold checkAt normalAt
  rw [paired,sub_zero,sub_zero,e.2,sub_self]

theorem linear {m : Nat} (b : Solid m) (t : Fin m → Time) (g : Fin (m+1)) :
    Along (checkAt b t g) := by
  exact ⟨normalAt b t g, -(dot (normalAt b t g) (b.world t g 0) + b.offset g),
    fun p => by rw [checkAt,Solid.dot_diff];ring⟩

end

abbrev headA (x : Sample) := (low x).succ
def signedA (x : Sample) (s : Fin (x.specimen.n+16) → Time) (k : Nat) :=
  x.specimen.body.signed s (headA x) (number W) (x.specimen.node k)

def lowOK (x : Sample) (s : Fin (x.specimen.n+16) → Time) :=
  ∀ k ∈ rim (some .a), signedA x s k < 0

theorem low_safe (h : lowOK x s) (p q : x.specimen.body.Point)
    (w : p.face = number W) (u : q.face = headA x) :
    ¬ x.specimen.body.motion.Touch s p q := by
  have f := strict (T:=x.specimen.table) (z:=s) (i:=Pattern.label .a) (p:=q.p)
    (linear x.specimen.body s (number W)) (by
      intro j hj e
      obtain ⟨k,hk,rfl⟩ := outer_corners (j:=some .a) (by decide) hj e
      rw [show Spatial.Panel.place x.specimen.body s = x.specimen.body.world s from rfl,at_image]
      exact h k hk) (by rw [show number (Pattern.label .a) = headA x by rfl,←u];exact q.mem)
  intro r
  change x.specimen.body.world s p.face p.p = x.specimen.body.world s q.face q.p at r
  change checkAt _ _ _ (x.specimen.body.world s (headA x) q.p) < 0 at f
  rw [←u,←r,w,at_face _ _ _ (by rw [←w]; exact p.mem)] at f
  exact (lt_irrefl _ f)

end Contact

end
end Bloom.Plan.MeshCert

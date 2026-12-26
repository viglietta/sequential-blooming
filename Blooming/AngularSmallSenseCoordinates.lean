import Blooming.AngularSmallSenseVary
import Blooming.AngularSmallSenseFar
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local
open Reference (truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

def ptA (x : Sample) (z : Fin (dim x) → Time) (k : ℕ) :=
  (body x).world z (A x) (x.ptAt k)
def rawA (x : Sample) (z : Fin (dim x) → Time) (k : ℕ) :=
  (body x).relative z (A x) (Local.W x) (x.ptAt k)
def castA (x : Sample) (z : Fin (dim x) → Time) (k : ℕ) :=
  projectW x.input (body x) z (A x) (x.ptAt k)
def sgA (x : Sample) (z : Fin (dim x) → Time) (k : ℕ) :=
  (body x).signed z (A x) (Local.W x) (x.ptAt k)
def gainA (x : Sample) (z : Fin (dim x) → Time) :=
  gain x.input (body x) z x.axes

private theorem paired {n : ℕ} (d : Solid n) (z : Fin n → Time) (f g : Fin (n+1)) (p a : V) :
    dot a (d.relative z f g p) =
    dot (d.world z g a - d.world z g 0) (d.world z f p - d.world z g 0) := by
  rw [← Solid.common d z f g p,Contact.paired,sub_zero,sub_zero]

theorem position (x : Sample) (u : Fin (dim x) → Time) (a : V) (k : ℕ) :
    dot a (rawA x u k) = dot (moveAxis x u a) (ptA x u k - viewW x u 0) :=
  paired (body x) u (A x) (Local.W x) (x.ptAt k) a

theorem projected (x : Sample) (u : Fin (dim x) → Time) (a : V) (k : ℕ) :
    dot a (castA x u k) = dot a (rawA x u k) - sgA x u k * dot a (wallNormal x) := by
  exact (Solid.dot_diff a (rawA x u k) (sgA x u k • wallNormal x)).trans (by rw [Corner.mul])

theorem scaled (x : Sample) (u : Fin (dim x) → Time) :
    gainA x u = -dot (vectorQ x u) (moveAxis x u (wallNormal x)) := by
  have e := paired (body x) u (Local.W x) (origin x.input) (wallNormal x) x.axes.S
  have f := paired (body x) u (Local.W x) (origin x.input) 0 x.axes.S
  have l := congrArg₂ (fun a b : ℝ => -(a-b)) e f
  rw [←Solid.dot_diff,←Solid.dot_diff,sub_sub_sub_cancel_right] at l
  exact l

namespace View
variable (j : View ℱ X s) (h : Trend ℱ c X truth)
include j h

theorem spot {k : ℕ} {a : V} (l : Close ℱ (shift X) (fun i => (X i).ptAt k) (fun _ => a) a) :
    Close ℱ (shift X) (fun i => ptA (X i) (s i) k) (fun _ => a) a :=
  (h.backing j.base l.left).aspect.trans l

theorem read {k : ℕ} {a b : V} {G : α → V}
    (p : Close ℱ (shift X) (fun i => moveAxis (X i) (s i) (G i)) (fun _ => b) b)
    (l : Close ℱ (shift X) (fun i => (X i).ptAt k) (fun _ => a) a) :
    Near ℱ (shift X) (fun i => dot (G i) (rawA (X i) (s i) k))
      (fun _ => dot b a) (dot b a) :=
  (p.dot ((j.spot h l).sub (j.anchor h))).change (fun _ => (position ..).symm)
    (fun _ => by rw [sub_zero]) (by rw [sub_zero])

theorem signed {k : ℕ} {a : V}
    (l : Close ℱ (shift X) (fun i => (X i).ptAt k) (fun _ => a) a) :
    Near ℱ (shift X) (fun i => sgA (X i) (s i) k)
      (fun _ => dot (pt truth Tangent.normal) a) (dot (pt truth Tangent.normal) a) :=
  ((j.read h (j.transport h h.wallNormal.left j.normal) l).sub h.wallOffset).change
    (fun _ => rfl) (fun _ => sub_zero _) (sub_zero _)

theorem down : Near ℱ (shift X) (fun i => gainA (X i) (s i)) (fun _ => -1) (-1) := by
  have u := ((j.height.sub j.zero).dot (j.transport h h.wallNormal.left j.normal)).neg
  have a : dot (pt truth Tangent.normal) (pt truth Tangent.normal) = 1 := by
    rw [←Panel.normal_eq h.box,dot_turn,dot_turn]
    exact child_one h.box
  exact u.change (fun i => (scaled _ _).symm) (fun i => by rw [sub_zero,a]) (by rw [sub_zero,a])

end View
end
end Bloom.Plan.MeshCert.Accuracy

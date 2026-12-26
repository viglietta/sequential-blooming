import Blooming.AngularSmallSenseBoxLimit
import Blooming.PanelUpper
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

open Cert.Ref.PanelB (P E)
open Plan.MeshCert.Contact (high openB evaluated)

variable (X : Sample) (p : PhysicalTest.Point)

def back (e : V) := turn ((body X).hinge (high X)).w (-1) e
def out := (body X).lift (high X)

theorem pull (e z t : V) : dot (back X e) (z-t) = dot e (out X z - out X t) := by
  let b := ((body X).hinge (high X)).w
  rw [← dot_turn b 1,back,Realize.inv_turn]
  simp only [out,Solid.lift,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right]
  rfl

theorem atA {q : V} (h : (body X).onFace (A X) q) :
    25*q.1 - 10*q.2.1 - 2*q.2.2 = 1440 := by
  have u := Plan.MeshCert.Start.onRaw X (j:=Pattern.label .a) h
  change dot (Target.real ((25,-10,-2) : Target.PointQ)) q = ((1440:ℚ):ℝ) at u
  norm_num [dot,Target.real] at u
  linarith only [u]

theorem endpoints {q : V} (u : (body X).onFace (B X) q) (z : (body X).onFace (A X) q) :
    30*q.2.1+q.2.2 = 4230 := by
  have w := (Plan.MeshCert.Contact.orientation (x:=X) u).1
  linarith only [w,atA X z]

theorem zero : out X (pos X 0) = (396,0,4230) := by
  have u : (body X).onFace (number Pattern.H) (pos X 0) :=
    vertex X 0 (f:=Pattern.H) List.mem_cons_self
  have w := u.2
  have e : (body X).plane (number Pattern.H) = (0,-1,0) ∧
      (body X).offset (number Pattern.H) = 0 := Plan.MeshCert.Start.base X
  rw [e.1,e.2] at w
  norm_num [dot] at w
  have j := endpoints X (B0 X) (a0 X)
  unfold out
  rw [openB (x:=X) (B0 X)]
  simp [w] at j ⊢
  exact j

def vector := P p Cert.Ref.Tangent.L - E p Cert.Ref.Tangent.m • P p Cert.Ref.F
def score (q : V) := dot (back X (vector p)) (q-pos X 0)
def along (q : V) := dot (back X (0,0,-1)) (q-pos X 0)

theorem score_eq (q : V) : score X p q = Trial.edge p (out X q) := by
  rw [score,pull,zero]
  change _ = Cert.Ref.PanelB.g p _
  rw [Cert.Ref.PanelB.g,Cert.Ref.PanelB.base]
  unfold vector
  simp [dot]
  ring

theorem along_eq (q : V) : along X q = 4230 - (out X q).2.2 := by
  rw [along,pull,zero]
  simp [dot]

theorem score_zero {q : V} (u : (body X).onFace (B X) q) (z : (body X).onFace (A X) q) :
    score X p q = 0 := by
  rw [score_eq]
  change Cert.Ref.PanelB.g p ((body X).lift (high X) q) = _
  rw [openB (x:=X) u,evaluated,endpoints X u z,sub_self,mul_zero,zero_div]

private theorem transfer {n : ℕ} (b : Solid n) (j : Fin n) (q : V) :
    dot (b.plane (b.tree.parent j)) (b.lift j q) =
      b.offset (b.tree.parent j) + (dot (b.plane j.succ) q - b.offset j.succ) := by
  have w := dot_turn (b.hinge j).w 1 (b.plane j.succ) (q-b.pin j)
  have e : turn (b.hinge j).w 1 (b.plane j.succ) = b.plane (b.tree.parent j) :=
    normal (b.unit _) (b.unit _) (b.adjacent j)
  rw [e,Solid.dot_diff,b.child] at w
  change dot (b.plane (b.tree.parent j)) (b.pin j + turn (b.hinge j).w 1 (q-b.pin j)) = _
  rw [dot_plus,w,b.parent]

theorem lifted_height (q : V) :
    -1*(dot ((body X).plane (B X)) q - (body X).offset (B X)) = Trial.sensor p (out X q) := by
  have a : X.specimen.body.tree.parent (high X) = number Pattern.H := by
    rw [X.specimen.table.fixed,Plan.MeshCert.Contact.high,Realize.Data.index,tree_parent];rfl
  have k := transfer X.specimen.body (high X) q
  have t : X.specimen.body.plane (number Pattern.H) = (0,-1,0) ∧
      X.specimen.body.offset (number Pattern.H) = 0 := Plan.MeshCert.Start.base X
  rw [a,t.1,t.2,zero_add] at k
  change -1 * (dot (X.specimen.body.plane (high X).succ) q -
      X.specimen.body.offset (high X).succ) = Cert.Ref.PanelB.q p (X.specimen.body.lift (high X) q)
  rw [←k,Cert.Ref.PanelB.q,Cert.Ref.PanelB.Y]
  simp only [dot,zero_mul,one_mul,neg_mul,zero_add,add_zero,neg_neg]
end Local
end
end Bloom.Angular.Sense

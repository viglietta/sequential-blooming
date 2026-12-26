import Blooming.PanelBEval
import Bloom.CertSweep

namespace Bloom.Cert.Ref.PanelB
open Spatial
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable (x : Param → ℝ)
theorem Y : P x Tangent.Y = (0,1,0) := by
  rw [Tangent.Y,mk,nu,nu]; norm_num

theorem anchorB : anchor .B = 0 := by decide
theorem parentB : parent .B = .H := by decide

theorem drive : P x (V.scale 1 (w .B)) = (0,0,-(Real.sqrt 5+2)) := by
  rw [scale,nu,w,parentB,scale,div,nu,add,nu,dot,cross]
  change ((1:Nat):ℝ) • (_ • Spatial.cross (P x (Ref.unit B.N)) (P x (Ref.unit H.N))) = _
  simp only [normalB,normalH,plane]
  have t := half x
  rw [Tangent.halfB,div,norm,cross,tangentNormal,Y,sub,nu,dot,tangentNormal,Y] at t
  norm_num [Spatial.cross,Spatial.dot] at t ⊢
  rw [show (Real.sqrt 5)⁻¹=1/Real.sqrt 5 by simp,mag] at t
  rw [show -2 + -Real.sqrt 5 = -(Real.sqrt 5 + 2) by ring, ← t]
  ring

theorem axis : P x Tangent.axisB = (0,0,-1) := by
  rw [Tangent.axisB,unit,cross,tangentNormal,scale,neg,nu,Y]
  norm_num [Spatial.cross,Spatial.sq,Spatial.dot]

theorem origin : P x O = (-196,0,-2230) := by
  simp only [O,old,mk,neg,nu x 196,nu x 2230,nu x 0]; norm_num
theorem base : P x Tangent.baseB = (396,0,4230) := by
  simp only [Tangent.baseB,mk,nu x 396,nu x 4230,nu x 0]; norm_num
theorem first : P x (node 0) = (200,0,2000) := by
  simp only [node,old,mk,nu x 200,nu x 2000,nu x 0]; norm_num

def deployed (k : Nat) :=
  P x (Sweep.turn .B (some 1) ⟨node k,some k⟩).point
def translated (k : Nat) := deployed x k - P x O

theorem effect {k : Nat} {y z : ℝ} (e : P x (node k) = (200-2*y,y,z)) :
    deployed x k = (200+Real.sqrt 5*y,0,z) := by
  have v := drive x
  rw [scale,nu,Nat.cast_one,one_smul] at v
  unfold deployed
  simp only [Sweep.turn,anchorB,plus,scale,div,add,dot,cross,minus,
    v,first,e,nu x 2,nu x 1]
  norm_num [Spatial.cross,Spatial.dot]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor
  · field_simp
    linear_combination (-(Real.sqrt 5+2)*y) * h
  · field_simp
    linear_combination -y * h

theorem endpoint :
    deployed x 1 = P x Tangent.endpoint + P x O := by
  have h : P x (node 1) = (200-2*100,100,-1000) := by
    simp only [node,old,mk,neg,nu x 0,nu x 100,nu x 1000];norm_num
  rw [effect x h,Tangent.endpoint,plus,base,origin]
  simp only [Ref.axis,plus,scale,div,mul,add,cross,minus,axis,half,base,mk,
    nu x 196,nu x 100,nu x 1230,nu x 2,nu x 1]
  norm_num [Spatial.cross]
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor
  · field_simp
    nlinarith [congrArg (fun a => Real.sqrt 5*a) h5]
  · field_simp
    nlinarith

theorem evalY (p : Pt) : E x p.y = (P x p).2.1 := rfl

theorem extra : P x (node 18) = (0,100,0) := by
  simp only [node,vertex,scale,div,dot,cross,plus,evalY,A,r,B,normalized,Ref.base,
    old,minus,mk,neg,nu x 0,nu x 1,nu x 15,nu x 200,nu x 100,
    nu x 2000,nu x 1000]
  norm_num [Spatial.cross,Spatial.dot,E,Expr.eval]
end
end Bloom.Cert.Ref.PanelB

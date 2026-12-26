import Blooming.AngularSmallSenseMeet
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense
open EmitPlane
open Cert.Ref
open Cert.Ref.Panel (U pt eval)
open Tangent
namespace Still
open Trial (ev)
variable (x : Point)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem pair (h : Cert.Brackets bounds x) :
    dot ground (cross seat (U x .c)) ≠ 0 ∧ dot seat (cross (U x .c) (pt x Tangent.normal)) ≠ 0 := by
  have test (a b d : Pt) (e : Cert.Expr.positive bounds
      (Cert.V.dot a (Cert.V.cross b d)*Cert.V.dot a (Cert.V.cross b d)) = true) :
      dot (pt x a) (cross (pt x b) (pt x d)) ≠ 0 := by
    have k : 0 < dot (pt x a) (cross (pt x b) (pt x d)) *
        dot (pt x a) (cross (pt x b) (pt x d)) := Cert.Expr.pos Cert.realRoot h e
    exact left_ne_zero_of_mul k.ne'
  have e := fixed x 0
  rw [←e.2.2.1,←e.2.2.2.1]
  exact ⟨test groundX seatX (unit c.N) (by decide +kernel),
    test seatX (unit c.N) Tangent.normal (by decide +kernel)⟩

theorem v0 (h : Cert.Brackets bounds x) : ev 0 x Correct.V0 = pt x D4 := by
  obtain ⟨a,b,_,_,d,e⟩ := fixed x 0
  rw [Correct.V0,eval_meet,b,a,wall,e,d,Trial.knob]
  have y := line x
  simp only [Pi.zero_apply,Rat.cast_zero,zero_smul,sub_zero]
  exact inter (pair x h).1 y.2.1 y.1 y.2.2.2.1

theorem tipSeat (h : Cert.Brackets bounds x) :
    dot seat (pt x (trim D4)) = 1440 ∧ dot (U x .c) (pt x (trim D4)) = 0 ∧
    dot (pt x Tangent.normal) (pt x (trim D4)) = 0 := by
  have j := line x
  refine ⟨?_,?_,?_⟩
  · rw [trim,Panel.sub_pt,Panel.scale_pt,Panel.sub_pt,dot_minus,dot_right,dot_minus,j.1,j.2.2.1,
      sub_self,mul_zero,sub_zero]
  · rw [trim,Panel.sub_pt,Panel.scale_pt,Panel.sub_pt,dot_minus,dot_right,dot_minus,j.2.2.2.1,
      j.2.2.2.2,sub_self,mul_zero,sub_zero]
  rw [←Panel.trim_eq h]
  exact Panel.clip h (by decide) (by decide)

theorem cap (h : Cert.Brackets bounds x) :
    Trial.pointA 0 x = pt x (trim D4) := by
  obtain ⟨a,_,_,_,d,_⟩ := fixed x 0
  rw [Trial.pointA,Correct.cap,eval_meet,a,wall,Trial.lifted,d,Trial.knob,Trial.knob]
  have y := tipSeat x h
  simp only [Pi.zero_apply,Rat.cast_zero,zero_smul,sub_zero]
  exact inter (pair x h).2 y.1 y.2.1 y.2.2

end Still
end
end Bloom.Plan.MeshCert.Accuracy

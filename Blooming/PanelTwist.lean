import Blooming.PanelWeight
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Realize Target
open Cert.Ref.Panel (pt U)
open Cert.Ref (bounds)
open Pattern
namespace Trend
variable (g : Trend ℱ c X v)

open Angular.Fan.Round
include g

theorem full_angle : Accuracy.Near ℱ (precision X)
    (fun i => (Angular.Fan.Round.full (X i).seed:ℝ)) (fun i => fullTurn (refAt c X i)) (fullTurn v) := by
  have a := (g.axis_D.dot g.axis_C).neg
  have b := (Accuracy.Near.const _ _ 1).add (g.axis_S.dot g.axis_C)
  refine (a.mul (b.inv (Cert.Ref.Panel.face_sign g.box).2.1.ne')).change ?_
    (fun i => projected (within (c:=c) (X:=X) i)) (projected g.box)
  intro i
  rw [Angular.Fan.Round.full,Rat.cast_mul,Rat.cast_inv,Rat.cast_sub,Rat.cast_one,
      (readings _).1,(readings _).2,sub_neg_eq_add]
  rfl

theorem half_angle : Accuracy.Near ℱ (precision X)
    (fun i => (half (X i).seed (Forge.agent (c i) (X i).input .h):ℝ))
    (fun i => smallTurn (refAt c X i)) (smallTurn v) := by
  have a := g.full_angle
  have b := Accuracy.Near.same (precision X) (g.root .h)
  have m : 0 < fullTurn v := Cert.Ref.Panel.Kpos g.box
  have p : 0 < v .h := (Cert.Ref.Panel.face_sign g.box).2.2.2.2
  have den : 1+fullTurn v*v .h ≠ 0 := by positivity
  refine ((a.sub b).div ((Accuracy.Near.const _ _ 1).add (a.mul b)) den).change ?_
    (fun i => (Cert.Ref.Panel.stop_value (within (c:=c) (X:=X) i)).symm)
    (Cert.Ref.Panel.stop_value g.box).symm
  intro i
  simp only [half,Rat.cast_mul,Rat.cast_sub,Rat.cast_inv,Rat.cast_add,Rat.cast_one,div_eq_mul_inv]
  rfl

omit g in
theorem half_eq {n : ℕ} (p q : Seed n) (h : ℚ) (eu : p.u = q.u)
    (ec : p.cScale = q.cScale) (ed : p.dScale = q.dScale) (es : p.sScale = q.sScale) :
    half p h = half q h := by
  unfold half Angular.Fan.Round.full sine cosine
  rw [eu,ec,ed,es]

omit g in
theorem norm_eq {n : ℕ} (p q : Seed n) (k : ℕ) (h : ℚ) (e : p.u = q.u) :
    half (normalize p k) h = half (normalize q k) h := by
  apply half_eq
  · exact e
  · rfl
  · exact congrArg (fun z => invMag (842805 * Angular.Fan.Round.base z) k) e
  exact congrArg (fun z => invMag (Angular.Fan.Round.base z) k) e

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.AngularSmallLimitAxes

namespace Bloom.Angular.Fan.Round
open Plan Plan.EmitPlane Target Spatial Realize Filter Topology
open Cert.Ref
open Cert.Ref.Panel (U pt)
noncomputable section
variable {n : Nat} {b : Seed n} {α : Type} {ℱ : Filter α}
    {v : Tangent.Point} {k : α → Nat} {y : ∀ i, Seed (k i)} {p : α → Nat}

theorem readings (b : Seed n) :
    (sine b:ℝ) = -dot (real b.D) (front b) ∧
    (cosine b:ℝ) = -dot (real b.S) (front b) := by
  unfold sine cosine front
  push_cast
  rw [transport_smul,dot_right,dot_right,←mul_neg,←mul_neg,
    show real EmitPlane.Support.fixedC.1 = wall by rfl,
    (base_form b).2.2.2.1,(base_form b).2.2.2.2.1]
  exact ⟨rfl,rfl⟩

theorem projected (box : Cert.Brackets Cert.Ref.bounds v) :
    (-dot (cross (U v .c) (arm v)) (U v .C)) * (1 + dot (U v .c) (U v .C))⁻¹ =
    fullTurn v := by
  have e := congrArg (dot (arm v)) (Panel.W_c box)
  rw [Panel.w_pt,show Cert.Ref.parent .c = .C by rfl,vector,dot_right,dot_right] at e
  have x : dot (arm v) (cross (U v .c) (U v .C)) =
      -dot (cross (U v .c) (arm v)) (U v .C) := by simp [cross,dot];ring
  rw [x,show dot (arm v) (pt v Tangent.edge) = 1 from Panel.unitE v,mul_one] at e
  rw [mul_comm]
  exact e

theorem Approach.full_limit (g : Approach ℱ y v) (box : Cert.Brackets Cert.Ref.bounds v) :
    Tendsto (fun i => (full (y i):ℝ)) ℱ (𝓝 (fullTurn v)) := by
  rw [← projected box]
  have a := (tend_dot g.depth g.parent).neg
  have d := (tend_dot g.height g.parent).const_add 1
  apply (a.mul (d.inv₀ (Panel.face_sign box).2.1.ne')).congr'
  exact Eventually.of_forall (fun i => by
    dsimp only
    rw [full,Rat.cast_mul,Rat.cast_inv,Rat.cast_sub,Rat.cast_one,
      (readings _).1,(readings _).2,sub_neg_eq_add])

theorem Approach.half_limit (g : Approach ℱ y v) (box : Cert.Brackets Cert.Ref.bounds v)
    {h : α → ℚ} (j : Tendsto (fun i => (h i:ℝ)) ℱ (𝓝 (v .h))) :
    Tendsto (fun i => (half (y i) (h i):ℝ)) ℱ (𝓝 (smallTurn v)) := by
  have m := g.full_limit box
  have u : 0 < fullTurn v := Panel.Kpos box
  have z : 0 < v .h := (Panel.face_sign box).2.2.2.2
  have r : smallTurn v = (fullTurn v - v .h) / (1 + fullTurn v * v .h) :=
    Panel.stop_value box
  rw [r,div_eq_mul_inv]
  apply ((m.sub j).mul (((m.mul j).const_add 1).inv₀ (by positivity))).congr'
  exact Eventually.of_forall fun i => by simp [half]

theorem Approach.cot_limit (g : Approach ℱ y v) (box : Cert.Brackets Cert.Ref.bounds v)
    {h : α → ℚ} (j : Tendsto (fun i => (h i:ℝ)) ℱ (𝓝 (v .h))) :
    Tendsto (fun i => (cot (half (y i) (h i)):ℝ)) ℱ (𝓝 (cotan (smallTurn v))) ∧
    Tendsto (fun i => (csc (half (y i) (h i)):ℝ)) ℱ (𝓝 (Realize.csc (smallTurn v))) := by
  have m := g.half_limit box j
  have a := (bounds24 box).1
  have z := (m.const_mul 2).inv₀ (by positivity)
  rw [cotan,Realize.csc,pow_two,div_eq_mul_inv,div_eq_mul_inv]
  exact ⟨(((m.mul m).const_sub 1).mul z).congr' (Eventually.of_forall fun _ => by simp [cot]),
    (((m.mul m).const_add 1).mul z).congr' (Eventually.of_forall fun _ => by simp [csc])⟩

end
end Bloom.Angular.Fan.Round

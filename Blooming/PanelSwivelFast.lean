import Blooming.PanelSwivelExact
namespace Bloom.Plan.MeshCert.Accuracy.Swivel
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
open Target Pattern
open Cert.Ref.Panel (pt U)
open Reference (truth)
open Trace (Flag)
open Finish.Chain
open Angular.Sense.Local (dim)
variable {x : Sample}

open Realize (tend_dot tend_cross)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pole_angle {v : PhysicalTest.Point} (h : Cert.Brackets Cert.Ref.bounds v) :
    1 + dot (U v .P) Start.H < dot pole (cross (U v .P) Start.H) := by
  rw [←oldpole v,←Start.hh_eval v]
  have e := Cert.Expr.pos Cert.realRoot h
    (e:=Cert.V.dot Cert.Ref.F (Cert.V.cross (Cert.Ref.unit Cert.Ref.P.N) Start.hh) -
      (1+Cert.V.dot (Cert.Ref.unit Cert.Ref.P.N) Start.hh)) (by decide +kernel)
  change 0 < dot (pt v Cert.Ref.F) (cross (U v .P) (pt v Start.hh)) -
    (((1:Int):ℝ) + dot (U v .P) (pt v Start.hh)) at e
  rw [Int.cast_one] at e
  exact sub_pos.mp e

theorem fast (g : Trend ℱ c X truth) : ∀ᶠ i in ℱ, 1 < speed (X i) .P := by
  have p := (fixedP g).left
  have u : Tendsto (fun _ => Start.H) ℱ (𝓝 Start.H) := tendsto_const_nhds
  have a := (tend_dot p u).const_add 1
  have b := tend_dot (tendsto_const_nhds (x:=pole)) (tend_cross p u)
  filter_upwards [a.eventually_lt b (pole_angle g.box)] with i r
  have y : 0 < 1 + dot (unitF (X i) .P) ((Finish.body (X i)).plane
      ((Finish.body (X i)).tree.parent (idxP (X i)))) :=
    (Finish.body (X i)).adjacent _
  change 1 < dot pole (vector (unitF (X i) .P) ((Finish.body (X i)).plane
      ((Finish.body (X i)).tree.parent (idxP (X i)))))
  rw [parentP,(Start.base _).1] at y ⊢
  rw [vector,dot_right,inv_mul_eq_div,lt_div_iff₀ y,one_mul]
  exact r

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

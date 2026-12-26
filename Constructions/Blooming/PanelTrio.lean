import Blooming.PanelIdeal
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

open Trace (Flag)
open Angular.Fan (transport_sub transport_smul)

theorem trio {r z : V} (u : Spatial.sq r = 1) (w : Spatial.sq z = 1)
    (p : dot z r = 0) (x : V) :
    x = dot r x • r + dot (cross z r) x • cross z r + dot z x • z := by
  have a : cross (cross z r) r = -z := by
    rw [double_cross,p,show dot r r = 1 from u,zero_smul,one_smul,zero_sub]
  have b : cross (cross z r) z = r := by
    rw [double_cross,dot_swap r z,p,show dot z z = 1 from w,zero_smul,one_smul,sub_zero]
  have c : dot (cross z r) (cross z r) = 1 := by
    rw [show ∀ d f g : V, dot d (cross f g) = dot (cross d f) g from by
      intro d f g;simp [dot,cross];ring,b];exact u
  have e := cross_twice (cross z r) (cross z r) x
  rw [c,one_smul,double_cross z r x,cross_sub,cross_smul,cross_smul,a,b] at e
  linear_combination (norm := module) (1:ℝ) • e

theorem rotate_sum (w x y : V) : turn w 1 (x+y) = turn w 1 x + turn w 1 y := by
  rw [turn,turn,turn,cross_add,cross_add,smul_add,smul_add];abel

theorem trio_stage (h : Cert.Brackets bounds v) (p : V) :
    stage v p = dot (arm v) p • stage v (arm v) +
    dot (cross (U v .c) (arm v)) p • stage v (cross (U v .c) (arm v)) +
    dot (U v .c) p • stage v (U v .c) := by
  have f := trio (Cert.Ref.Panel.unitE v) (child_one h) (Cert.Ref.Panel.perpendicular v) p
  unfold stage
  conv_lhs => rw [f]
  simp only [rotate_sum,turn_smul]
  rfl

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

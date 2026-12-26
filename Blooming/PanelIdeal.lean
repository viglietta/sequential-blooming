import Blooming.PanelFrameError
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

open Cert.Ref.Panel

def stage (v : PhysicalTest.Point) (p : V) :=
  turn (vector (U v .C) (U v .P)) 1 (turn (vector (U v .c) (middle v)) 1 p)

theorem stage_ref (h : Cert.Brackets bounds v) (p : V) :
    stage v p = turn (Cert.Ref.Panel.W v .C) 1 (turn (Cert.Ref.Panel.W v .c) (eval v Cert.Ref.stop) p) := by
  have e : vector (U v .C) (U v .P) = Cert.Ref.Panel.W v .C := (w_pt v .C).symm
  rw [stage,e,(halves h).2.1,W_c h,turn_scale,turn_scale,one_mul]
  rfl

theorem stage_normal (h : Cert.Brackets bounds v) :
    stage v (U v .c) = pt v Cert.Ref.Tangent.normal := by
  rw [stage_ref h,normal_eq h]

theorem stage_zero (p : PhysicalTest.Point) : stage p 0 = 0 := by
  have a (w : V) : turn w 1 0 = 0 := by simp [turn,cross]
  rw [stage,a,a]

theorem stage_arm (h : Cert.Brackets bounds v) :
    stage v (arm v) = pt v (Cert.Ref.axis Cert.Ref.F Cert.Ref.y Cert.Ref.Tangent.edge) := by
  rw [stage_ref h,W_C h,W_c h,turn_scale,one_mul,turn_scale,arm,axis_pt v (unitF v)]
  rw [Spatial.axis (pt v Cert.Ref.Tangent.edge) (pt v Cert.Ref.Tangent.edge) (by simp [cross,mul_comm])]

theorem stage_side (h : Cert.Brackets bounds v) :
    stage v (cross (U v .c) (arm v)) = pt v (Cert.Ref.axis Cert.Ref.F Cert.Ref.y
      (Cert.Ref.axis Cert.Ref.Tangent.edge (-Cert.Ref.h) Cert.Ref.Tangent.dir)) := by
  rw [stage_ref h,W_C h,turn_scale,one_mul,stopped h,arm,anti,show ∀ w a : V, ∀ r : ℝ,
    turn w r (-a) = -turn w r a from by
      intro w a r
      have t : turn w r 0 = 0 := by simp [turn,cross]
      rw [←zero_sub,←turn_diff,t,zero_sub],
    axis_cross,rawChild,c_end h,←anti,N_eq,axis_pt v (unitF v),axis_pt v (unitE v)]
  rfl

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

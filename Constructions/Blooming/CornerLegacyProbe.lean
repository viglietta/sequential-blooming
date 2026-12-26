import Blooming.CornerLegacyRows

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane Filter Topology
open Cert.Ref (bounds plane Plane node O base)
open Cert.Ref.Panel (relative U pt eval)
open Cert (realRoot)
open Realize (arm tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Past

open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (transport_add transport_smul transport_sub)
variable {k : Fin 30}

open Cert.Ref (T a unit axis)
open Cert.Ref.Tangent (edge normal)
open Cert.Ref.Panel (unit_pt axis_pt oldE unitF unitE N_eq)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

def ray := axis Cert.Ref.F Cert.Ref.y
  (axis (unit (Cert.Ref.old 6 - O)) (-Cert.Ref.h) (unit Cert.Ref.C.N))

theorem same_ray (v : PhysicalTest.Point) : pt v ray = pt v normal := by
  have e : pt v (unit (Cert.Ref.old 6 - O)) = pt v edge := by
    rw [unit_pt,Cert.Ref.Panel.sub_pt,oldE,edge,unit_pt]
  have h : Spatial.sq (pt v (unit (Cert.Ref.old 6-O))) = 1 := e ▸ unitE v
  have q : pt v (unit Cert.Ref.C.N) = pt v Cert.Ref.Tangent.N := N_eq v
  rw [ray,Cert.Ref.Tangent.normal,axis_pt v (unitF v),axis_pt v (unitF v),axis_pt v h,axis_pt v (unitE v),q,e]

theorem seat (v : PhysicalTest.Point) : eval v a.B = dot (pt v a.N) (pt v (Cert.Ref.old 6)) := by
  have q : Rows v 1 0 4 = (18000-18000*v .u) • ((25,-10,-2):V) := by
    ext <;> norm_num [Rows,pt,vec,Cert.Expr.point,Cert.Expr.eval,Cert.Ref.old,
      Cert.Ref.u,cross] <;> ring
  change dot (Rows v 1 0 4) (pt v (Cert.Ref.old 1)) = dot (Rows v 1 0 4) _
  rw [q,dot_left,dot_left]
  norm_num [pt,vec,Cert.Expr.point,Cert.Expr.eval,Cert.Ref.old,dot]

theorem probe (box : Cert.Brackets bounds v) {j : Nat} (a₀ : j ∈ Cert.Ref.cycle .a)
    (t₀ : j ∈ Cert.Ref.cycle .T) : dot (pt v normal) (relative v j) = 0 := by
  have g : dot (pt v a.N) (pt v (node j)) = eval v a.B :=
    Cert.Ref.planar realRoot box (f:=.a) (i:=j) a₀
  have h : dot (pt v T.N) (pt v (node j)) = eval v T.B :=
    Cert.Ref.planar realRoot box (f:=.T) (i:=j) t₀
  have p : dot (pt v (unit a.N)) (pt v (node j)) =
      dot (pt v (unit a.N)) (pt v (Cert.Ref.old 6)) := by
    rw [unit_pt,dir,dot_left,dot_left,g,seat]
  change dot (pt v ray + pt v (unit a.N)) (pt v (node j)) =
    dot (pt v ray) (pt v O) + dot (pt v (unit a.N)) (pt v (Cert.Ref.old 6)) at h
  rw [dot_swap,dot_plus,dot_swap _ (pt v ray),dot_swap _ (pt v (unit a.N)),p] at h
  rw [relative,dot_minus,←same_ray,add_right_cancel h,sub_self]

end Past
end
end Bloom.Plan.MeshCert

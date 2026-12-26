import Blooming.MeshCertLimit

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Trace (Flag)
open Filter Topology
open Angular.Fan (Axes)
open Cert.Ref (bounds)
open Cert.Ref.Panel (relative U pt eval)
open Realize (prototype arm i₀ members tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}

open Cert.Ref (d0 c C node O planar)
open Cert.Ref.Panel (delta)
open Cert.Ref.Tangent (Y edge)
open Realize (atCorner)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def originDir (v : PhysicalTest.Point) := cross (U v .c) (arm v)
def normalZ (v : PhysicalTest.Point) := pt v d0
def normalH (v : PhysicalTest.Point) := pt v Y

theorem reference_signs (box : Cert.Brackets bounds v) :
    dot (pt v C.N) (originDir v) ≠ 0 ∧
    dot (normalZ v) (cross (U v .c) (originDir v)) ≠ 0 ∧
    dot (normalH v) (cross (U v .c) (arm v)) ≠ 0 ∧
    dot (arm v) (relative v 4) ≠ 0 := by
  let s := Cert.Ref.unit c.N
  let d := Cert.V.cross s edge
  have neg (x : Cert.Ref.X) (e : Cert.Expr.positive bounds (-x) = true) : eval v x ≠ 0 :=
    (neg_pos.mp (Cert.Expr.pos Cert.realRoot box e)).ne
  exact ⟨neg (Cert.V.dot C.N d) (by decide +kernel),
    neg (Cert.V.dot d0 (Cert.V.cross s d)) (by decide +kernel),
    neg (Cert.V.dot Y d) (by decide +kernel),
    (Cert.Expr.pos Cert.realRoot box (e:=Cert.V.dot edge (node 4-O)) (by decide +kernel)).ne'⟩

theorem old27 (box : Cert.Brackets bounds v) :
    dot (U v .c) (atCorner v 27) = 0 ∧
    dot (originDir v) (atCorner v 27) = 0 ∧
    dot (normalZ v) (atCorner v 27) = 1/1000 := by
  have rc : dot (pt v c.N) (pt v (node 15)) = eval v c.B :=
    planar Cert.realRoot box (f:=.c) (by decide)
  have rC : dot (pt v C.N) (pt v (node 15)) = eval v C.B :=
    planar Cert.realRoot box (f:=.C) (by decide)
  have h : dot (U v .c) (atCorner v 27) = 0 := by
    change dot (pt v (Cert.Ref.unit c.N)) (pt v (node 15) - pt v O) = 0
    rw [Cert.Ref.Panel.unit_pt,dir,dot_left,dot_minus,rc]
    have m : eval v c.B = dot (pt v c.N) (pt v O) := by
      change dot (pt v c.N) (pt v (Cert.Ref.old 6)) = _
      rw [←sub_eq_zero,←dot_minus,Cert.Ref.Panel.oldE,Cert.Ref.Panel.rawc,dot_swap,
        dot_perp]
    rw [m,sub_self,mul_zero]
  refine ⟨h,?_,?_⟩
  · have g : dot (pt v C.N) (atCorner v 27) = 0 := by
      change dot (pt v C.N) (pt v (node 15)-pt v O) = 0
      rw [dot_minus,rC]
      let a := pt v (Cert.Ref.old 3)
      let b := pt v (Cert.Ref.old 6)
      let t := pt v O
      let m := cross (b-a) (t-a)
      change dot m a / m.2.1 - dot ((((1:Int):ℝ) / m.2.1) • m) t = 0
      have u : dot m t - dot m a = 0 := by rw [←dot_minus];exact orthogonal ..
      rw [dot_left,Int.cast_one,sub_eq_zero.mp u]
      ring
    have r : dot (pt v C.N) (arm v) = 0 := by
      rw [Cert.Ref.Panel.rawC,arm,edge,Cert.Ref.Panel.unit_pt,dir,dot_left,dot_right,
        orthogonal,mul_zero,mul_zero]
    have eq (u a b x : V) : dot (cross a b) x * dot u (cross a b) =
        dot u x * dot (cross a b) (cross a b) -
        dot u (cross b (cross a b)) * dot a x - dot u (cross (cross a b) a) * dot b x := by
      simp only [cross,dot];ring
    have t := eq (pt v C.N) (U v .c) (arm v) (atCorner v 27)
    have m : dot (pt v C.N) (cross (cross (U v .c) (arm v)) (U v .c)) = 0 := by
      rw [anti (cross _ _) _,cross_twice,
        show dot (U v .c) (arm v) = 0 from Cert.Ref.Panel.perpendicular v,zero_smul,zero_sub,
        neg_neg,dot_right,r,mul_zero]
    rw [g,h,m] at t
    simp only [zero_mul,mul_zero,sub_zero] at t
    exact (mul_eq_zero.mp t).resolve_right (reference_signs box).1
  · have rz : dot (pt v Cert.Ref.Z.N) (pt v (node 15)) = eval v Cert.Ref.Z.B :=
      planar Cert.realRoot box (f:=.Z) (by decide)
    change dot (((-(1:Int):Int):ℝ) • pt v d0) (pt v (node 15)) =
      -(dot (pt v d0) (pt v O)) - ((1:Int):ℝ)/((1000:Int):ℝ) at rz
    change dot (pt v d0) (pt v (node 15)-pt v O) = _
    rw [dot_minus]
    rw [dot_left] at rz
    norm_num at rz
    linarith only [rz]

theorem old28 (box : Cert.Brackets bounds v) :
    dot (U v .c) (atCorner v 28) = 0 ∧
    dot (arm v) (atCorner v 28) = 830 ∧
    dot (normalH v) (atCorner v 28) = 0 := by
  have e : pt v Realize.spine = arm v := by
    rw [Realize.spine,Cert.Ref.Panel.unit_pt,Cert.Ref.Panel.sub_pt,Cert.Ref.Panel.oldE,
      arm,edge,Cert.Ref.Panel.unit_pt]
  have g : atCorner v 28 = (830 / dot (arm v) (relative v 4)) • relative v 4 := by
    change pt v O + (((830:Int):ℝ)/dot (pt v Realize.spine) (relative v 4)) •
      relative v 4 - pt v O = _
    rw [e,Int.cast_ofNat,add_sub_cancel_left]
  have h : dot (U v .c) (relative v 4) = 0 := by
    rw [Cert.Ref.Panel.rawChild,Cert.Ref.Panel.oldD,dir,dot_left,orthogonal,mul_zero]
  have t : dot (normalH v) (relative v 4) = 0 := by
    rw [Cert.Ref.Panel.oldD]
    norm_num [normalH,pt,vec,Cert.Expr.point,Cert.Expr.eval,Y,Cert.Ref.Tangent.D4,dot]
  rw [g,dot_right,dot_right,dot_right,t,h,mul_zero,
    div_mul_cancel₀ _ (reference_signs box).2.2.2]
  exact ⟨rfl,rfl,rfl⟩

end
end Bloom.Plan.MeshCert

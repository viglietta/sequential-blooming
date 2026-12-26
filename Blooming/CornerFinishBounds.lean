import Blooming.CornerFinishFrame
import Blooming.CornerFinishFacing

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
namespace Chain
open Past (Front sumAt blendAt)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def unitF (x : Sample) (j : Flag) := (body x).plane (x.specimen.index j).succ
def Good (u : V) := 0 < dot u (2,1,24/5) ∧ dot u (0,0,1) < 0

structure Bounds (x : Sample) : Prop extends Order x where
  p : Tilt (unitF x .P)
  r : Tilt (unitF x .R)
  c : Tilt (unitF x .C)
  high : Good (unitF x .P)

theorem checked (box : Cert.Brackets bounds v) :
    Tilt (Cert.Ref.Panel.U v .P) ∧ Tilt (Cert.Ref.Panel.U v .C) ∧
      Good (Cert.Ref.Panel.U v .P) := by
  let a : Cert.Ref.Pt := ⟨-1,2,0⟩
  let f := Cert.Ref.d0
  let g : Cert.Ref.Pt := ⟨2,1,24/5⟩
  let z : Cert.Ref.Pt := ⟨0,0,1⟩
  have m : pt v a = roof := by
    norm_num [pt,vec,Cert.Expr.point,Cert.Expr.eval,a,roof]
  have e : pt v f = axis := by norm_num [pt,vec,Cert.Expr.point,Cert.Expr.eval,f,Cert.Ref.d0,axis]
  have p : pt v g = (2,1,24/5) := by
    change (((2:Int):ℝ),((1:Int):ℝ),((24:Int):ℝ)/((5:Int):ℝ)) = _
    norm_num
  have q : pt v z = (0,0,1) := by norm_num [pt,vec,Cert.Expr.point,Cert.Expr.eval,z]
  have test (b : Cert.Ref.Pt) (h : Cert.Expr.positive bounds
      (505 * Cert.V.dot a (Cert.V.cross b f) + 3188) = true) : Tilt (pt v b) := by
    have t : 0 < ((505:Int):ℝ) * dot (pt v a) (cross (pt v b) (pt v f)) +
        ((3188:Int):ℝ) := Cert.Expr.pos Cert.realRoot box h
    rw [m,e,Int.cast_ofNat,Int.cast_ofNat] at t
    unfold Tilt edge
    linarith only [t]
  let u := Cert.Ref.unit Cert.Ref.P.N
  refine ⟨test u (by decide +kernel),test (Cert.Ref.unit Cert.Ref.C.N) (by decide +kernel),?_⟩
  rw [Good,←p,←q]
  exact ⟨Cert.Expr.pos Cert.realRoot box (e:=Cert.V.dot u g) (by decide +kernel),
    neg_pos.mp (Cert.Expr.pos Cert.realRoot box (e:= -Cert.V.dot u z) (by decide +kernel))⟩

theorem limits (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, Bounds (X i) := by
  have const (x : V) : Tendsto (fun _ => x) ℱ (𝓝 x) := tendsto_const_nhds
  have t {f : α → V} {n : V} (g : Tendsto f ℱ (𝓝 n)) (b : Tilt n) :
      ∀ᶠ i in ℱ, Tilt (f i) :=
    ((tend_dot (const roof) (tend_cross g (const axis))).const_mul 505).eventually
      (lt_mem_nhds b)
  obtain ⟨p,c,e,b⟩ := checked box
  have k := h.legacy box
  filter_upwards [ordered h box, t k.root p, t k.strip p,
    t (k.corners.normal box (f:=.C) (by decide)) c,
    (tend_dot k.root (const (2,1,24/5))).eventually (lt_mem_nhds e),
    (tend_dot k.root (const (0,0,1))).eventually (gt_mem_nhds b)]
    with i h p r c a b
  exact ⟨h,p,r,c,a,b⟩

end Chain
end Finish
end
end Bloom.Plan.MeshCert

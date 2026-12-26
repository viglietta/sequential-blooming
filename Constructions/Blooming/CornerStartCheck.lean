import Blooming.CornerStartDual

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Pattern Target Filter Topology
open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (Axes Window)
open Realize (mag_nn mag_add mag_sub)
open Spatial.Branch (drift finish)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample}

namespace Start

variable {x : Sample}
open Angular.Fan (normal endNormal)

open Cert.Ref (bounds node O stop Kc)
open Cert.Ref.Panel (pt U eval relative)
open Realize (tend_dot tend_cross arm smallTurn cotan)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def zz : Cert.Ref.Pt := ⟨2,0,-15⟩
def hh : Cert.Ref.Pt := ⟨0,-1,0⟩

theorem zz_eval (v : PhysicalTest.Point) : pt v zz = z := by
  change (((2:Int):ℝ),((0:Int):ℝ),-((15:Int):ℝ)) = _
  norm_num [z]
theorem hh_eval (v : PhysicalTest.Point) : pt v hh = H := by
  change (((0:Int):ℝ),-((1:Int):ℝ),((0:Int):ℝ)) = _
  norm_num [H]

theorem reference_dual (box : Cert.Brackets bounds v) :
    Dual (U v .c) (arm v) := by
  let a := Cert.Ref.unit Cert.Ref.c.N
  let b := Cert.Ref.Tangent.edge
  let k := Cert.V.dot a (Cert.V.cross hh zz)
  let r := Cert.V.dot b (Cert.V.cross hh zz)
  let p := Cert.V.dot b (Cert.V.cross zz a)
  let q := Cert.V.dot b (Cert.V.cross a hh)
  let l := Cert.V.dot b (Cert.Ref.unit zz + hh)
  have m : eval v l = dot (arm v) (dir z + H) := by
    rw [←zz_eval v,←hh_eval v,←Cert.Ref.Panel.unit_pt]
    rfl
  have t : eval v k = K (U v .c) := by rw [K,←zz_eval v,←hh_eval v]; rfl
  have u : eval v r = K (arm v) := by rw [K,←zz_eval v,←hh_eval v]; rfl
  have g : eval v p = B (U v .c) (arm v) := by rw [B,←zz_eval v]; rfl
  have d : eval v q = C (U v .c) (arm v) := by rw [C,←hh_eval v]; rfl
  have pos (e : Cert.Ref.X) (h : Cert.Expr.positive bounds e = true) : 0 < eval v e :=
    Cert.Expr.pos Cert.realRoot box h
  constructor
  · rw [←t]; exact pos k (by decide +kernel)
  · rw [←u]; exact pos r (by decide +kernel)
  · rw [←g]; exact neg_pos.mp (pos (-p) (by decide +kernel))
  · rw [←d]; exact neg_pos.mp (pos (-q) (by decide +kernel))
  · rw [←g,←t,←m]; exact sub_pos.mp (pos (p-k*l) (by decide +kernel))

theorem reference_control (box : Cert.Brackets bounds v) :
    dot z (arm v) < -2 ∧ dot z (originDir v) < 0 ∧ 0 < dot z (U v .c) ∧
    mag (relative v 14) < 1 ∧ 3/4 < cotan (smallTurn v) := by
  let a := Cert.Ref.unit Cert.Ref.c.N
  let b := Cert.Ref.Tangent.edge
  let t := stop * Kc
  let q := node 14 - O
  have pos (e : Cert.Ref.X) (h : Cert.Expr.positive bounds e = true) : 0 < eval v e :=
    Cert.Expr.pos Cert.realRoot box h
  rw [←zz_eval v]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have e : 0 < -((2:Int):ℝ) - dot (pt v zz) (arm v) :=
      pos (-2 - Cert.V.dot zz b) (by decide +kernel)
    norm_num at e
    linarith
  · exact neg_pos.mp (pos (-Cert.V.dot zz (Cert.V.cross a b)) (by decide +kernel))
  · exact pos (Cert.V.dot zz a) (by decide +kernel)
  · have e : 0 < ((1:Int):ℝ) - Spatial.sq (relative v 14) :=
      pos (1 - Cert.V.dot q q) (by decide +kernel)
    rw [Int.cast_one,←mag_sq] at e
    nlinarith
  · have e : 0 < (2:Int) * (((1:Int):ℝ) - smallTurn v * smallTurn v) -
        (3:Int) * smallTurn v := pos (2*(1-t*t)-3*t) (by decide +kernel)
    norm_num at e
    apply (lt_div_iff₀ (mul_pos (by norm_num) (Realize.bounds24 box).1)).mpr
    linarith only [e]

end Start
end
end Bloom.Plan.MeshCert

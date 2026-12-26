import Blooming.CornerApproachCap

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
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Transit.GateC

theorem turn_in (w n y u : V)
    (a : 0 < dot (slope n w false) (u-y))
    (b : 0 < dot (slope n w true) (u-y))
    (t : Time) (p : 0 < t.val) :
    dot n (u + turn w t.val (y-u)) < dot n y := by
  have r (v : V) : dot v (u-y) = -dot v (y-u) := by rw [dot_minus,dot_minus];ring
  rw [r,neg_pos,slope,ite_eq_right (by decide),add_zero,cyclic] at a
  rw [r,neg_pos,slope,ite_eq_left rfl,dot_swap (_+_),dot_plus,dot_swap _ (cross n w),
    dot_swap _ (cross (cross n w) w),cyclic,cyclic,cyclic] at b
  have e : dot n (cross w (y-u)) + t.val * dot n (cross w (cross w (y-u))) < 0 := by
    have v := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) a.le
    linarith only [v,mul_neg_of_pos_of_neg p b]
  have h := mul_neg_of_pos_of_neg (div_pos (by positivity : 0 < 2*t.val)
    (denom_pos w t.val)) e
  rw [turn,dot_plus,dot_plus,dot_plus,dot_right,dot_right,dot_minus]
  have d := denom_pos w t.val
  field_simp at h ⊢
  linarith only [h]

theorem avoid (a : Slanted x) {p : ClockAt x} (s : Fixed x state p) :
    Separate x p .C (some .T,some .a) := by
  intro y z hy hz _ _ t pos hit
  have f : y.face = (x.specimen.index .T).succ := eq_face .T (by decide) hy
  have b : z.face = (x.specimen.index .a).succ := eq_face .a (by decide) hz
  have w := a y.p (f ▸ y.mem)
  have v := turn_in _ _ _ _ (w false) (w true) t pos
  have e : loc p (x.specimen.index .C) y t =
      x.specimen.actual (pulse state .C t.val) .C y.p := by
    refine (move s .T (by decide) (by decide) hy .C t).trans ?_
    simp only [Data.follow,fixedRoute,List.foldr_cons,List.foldr_nil,Data.actual,
      show pulse state .C t.val .P = 0 from rfl,show pulse state .C t.val .R = 0 from rfl,
      show pulse state .C t.val .T = 0 from rfl,Hinge.initial]
  rw [e,Data.at_pivot _ _ .C (by decide),initial s z (by rw [hz];decide)] at hit
  have r : (body x).onFace (x.specimen.index .a).succ z.p := b ▸ z.mem
  exact v.not_ge ((y.mem.1 _).trans_eq (r.2.symm.trans
    (congrArg (dot (x.specimen.plane (some .a))) hit.symm)))

end Transit.GateC
end Finish
end
end Bloom.Plan.MeshCert

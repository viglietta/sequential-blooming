import Blooming.AngularSmallSenseTruth
import Blooming.AngularSmallSenseCorners
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern
namespace Still
def other : Pt := ⟨176,90,1030⟩
def post : V := (-1215,4230,-162)
def postX : Pt := ⟨-1215,4230,-162⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem cross_seat (x : PhysicalTest.Point) (h : Cert.Brackets bounds x) :
    dot seat (cross post (pt x Tangent.normal)) ≠ 0 := by
  let e := Cert.V.dot seatX (Cert.V.cross postX Tangent.normal)
  have k : 0 < Panel.eval x (e*e) := Cert.Expr.pos Cert.realRoot h (e:=e*e) (by decide +kernel)
  have u : pt x postX = post := by
    norm_num [post,postX,pt,vec,Cert.Expr.point,Cert.Expr.eval]
  have j : 0 < dot (pt x seatX) (cross (pt x postX) (pt x Tangent.normal)) *
      dot (pt x seatX) (cross (pt x postX) (pt x Tangent.normal)) := k
  rw [(fixed x 0).2.2.1,u] at j
  exact left_ne_zero_of_mul j.ne'

theorem other_trim (x : PhysicalTest.Point) (h : Cert.Brackets bounds x) :
    dot seat (pt x (Tangent.trim other)) = 1440 ∧ dot post (pt x (Tangent.trim other)) = 0 ∧
    dot (pt x Tangent.normal) (pt x (Tangent.trim other)) = 0 := by
  have p : dot seat (pt x other) = 1440 ∧ dot post (pt x other) = 0 ∧ dot post (pt x Tangent.E0) = 0 := by
    norm_num [seat,post,other,pt,vec,Cert.Expr.point,Tangent.E0,Cert.Expr.eval,dot]
  let v := Cert.V.dot Tangent.normal (other-Tangent.E0)
  have nz : Panel.eval x v ≠ 0 := by
    have z : 0 < Panel.eval x v * Panel.eval x v :=
      Cert.Expr.pos Cert.realRoot h (e:=v*v) (by decide +kernel)
    exact left_ne_zero_of_mul z.ne'
  let t := Cert.V.dot Tangent.normal Tangent.E0 / v
  have w : pt x (Tangent.trim other) = pt x Tangent.E0 -
      Panel.eval x t • (pt x other-pt x Tangent.E0) := rfl
  have u : Panel.eval x t = dot (pt x Tangent.normal) (pt x Tangent.E0) / Panel.eval x v := rfl
  have k : dot (pt x Tangent.normal) (pt x other-pt x Tangent.E0) = Panel.eval x v := rfl
  rw [w,dot_minus,dot_right,dot_minus,p.1,(line x).2.2.1,dot_minus,dot_right,dot_minus,
    p.2.1,p.2.2,dot_minus,dot_right,k,u,div_mul_cancel₀ _ nz]
  simp
end Still

namespace Trend

open Reference (truth)
open Still (seat ground post other)
variable (h : Trend ℱ c X truth)

theorem at_post (x : Sample) : dot post (x.ptAt 23) = 0 := by
  have m : Past.Uses 23 (some .C) := by intro n;exact List.mem_cons_self
  simpa [post,nodeFace,Seed.half,Seed.row,EmitPlane.Support.fixedC,real] using m.eq x

theorem a23 : Past.Uses 23 (some .a) :=
  fun _ => List.mem_cons_of_mem _ List.mem_cons_self

include h
theorem high_shift : Near ℱ (shift X) (fun i => ((X i).seed.upper:ℝ)) (fun _ => 0) 0 := by
  refine ⟨h.past.upper,tendsto_const_nhds,1,zero_le_one,Eventually.of_forall fun i => ?_⟩
  rw [sub_zero,one_mul]
  apply le_trans _ (le_abs_self _)
  have a : (X i).seed.upper = highCap (c i) (X i).input := by rw [h.eq i];rfl
  rw [a,highCap,shift,h.step_eq]
  push_cast
  have k := (h.lim i).trans Forge.limit_le
  have y := Instrument.small (h.pos i) (k.trans (by norm_num)) (X i).input
  rw [abs_mul,abs_of_pos (pow_pos y.pos 4)]
  exact (mul_le_mul_of_nonneg_left (Blend.cap_budget (X i).input).2
    (pow_nonneg y.pos.le 4)).trans (Forge.pay_nu (h.pos i) k _)

theorem side23 : Close ℱ (shift X) (fun i => (X i).ptAt 23)
    (fun _ => pt truth (Tangent.trim other)) (pt truth (Tangent.trim other)) := by
  have m := (Close.const ℱ (shift X) seat).on_cramer (Close.const _ _ post) h.probe_near
    (Near.const _ _ 1440) (Near.const _ _ 0) h.high_shift (Still.cross_seat truth h.box)
    (K:=fun i => (X i).ptAt 23) (fun i => at_seat (X i) 23 a23) (fun i => at_post (X i))
    (fun i => (Past.cap_points (X i)).2.1)
  have y := Still.other_trim truth h.box
  have e := Still.inter (Still.cross_seat truth h.box) y.1 y.2.1 y.2.2
  exact m.change (fun _ => rfl) (fun _ => e) e

theorem side22 : Close ℱ (shift X) (fun i => (X i).ptAt 22)
    (fun _ => pt truth (Tangent.trim Tangent.D4)) (pt truth (Tangent.trim Tangent.D4)) := by
  have m := (Close.const ℱ (shift X) seat).on_cramer h.wall_near h.probe_near
    (Near.const _ _ 1440) h.wall_offset (h.low_offset.aspect.trans (h.knob_near .low))
    (Still.pair truth h.box).2
    (K:=fun i => (X i).ptAt 22) (fun i => at_seat (X i) 22 a22) (fun i => at_guard (X i) 22 w22)
    (fun i => (Past.cap_points (X i)).1)
  have y := Still.tipSeat truth h.box
  have e := Still.inter (Still.pair truth h.box).2 y.1 y.2.1 y.2.2
  exact m.change (fun _ => rfl) (fun _ => e) e

theorem side4 : Close ℱ (shift X) (fun i => (X i).ptAt 4)
    (fun _ => pt truth Tangent.D4) (pt truth Tangent.D4) := by
  have m := (Close.const ℱ (shift X) ground).on_cramer (Close.const _ _ seat) h.wall_near
    (Near.const _ _ 0) (Near.const _ _ 1440) h.wall_offset (Still.pair truth h.box).1
    (K:=fun i => (X i).ptAt 4) (fun i => at_ground (X i)) (fun i => at_seat (X i) 4 a4)
    (fun i => at_guard (X i) 4 w4)
  have y := Still.line truth
  have e := Still.inter (Still.pair truth h.box).1 y.2.1 y.1 y.2.2.2.1
  exact m.change (fun _ => rfl) (fun _ => e) e

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

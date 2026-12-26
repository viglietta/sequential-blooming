import Blooming.CornerExitHigh
import Blooming.CornerApproachCBands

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
open Cert.Ref (Pt)
open Cert.Ref.PanelB (P E)
open Contact (edgeScore stopFoot)
open Code (axis run timeCode)
abbrev Expr := Cert.Ref.X

def level (b : Bool) : ℝ := if b then 48/10 else 47/10

def tilt (b : Bool) : Expr := if b then 48/10 else 47/10

def refAxis := Cert.V.scale Cert.Ref.Tangent.m Cert.Ref.F - Cert.Ref.Tangent.L

def axisHigh (b : Bool) : Pt := refAxis - Cert.V.scale (tilt b) Cert.Ref.Tangent.Y

def shadow (v : PhysicalTest.Point) (c : ℝ) : Half :=
  ⟨P v refAxis - c • P v Cert.Ref.Tangent.Y, E v GateV.costHigh⟩

theorem shadow_eq (v : PhysicalTest.Point) (c : ℝ) (y : V) :
    (shadow v c).val y = -(edgeScore v c y) := by
  unfold Half.val shadow
  dsimp only [refAxis,GateV.costHigh]
  rw [Cert.Ref.PanelB.dot,Cert.Ref.PanelB.minus,Cert.Ref.PanelB.scale]
  simp [edgeScore,Cert.Ref.PanelB.g,Cert.Ref.PanelB.q,dot]
  ring

theorem axis_eq (v : PhysicalTest.Point) (b : Bool) :
    pt v (axisHigh b) = (shadow v (level b)).w := by
  have e : E v (tilt b) = level b := by
    cases b
    · change ((47:Int):ℝ)/((10:Int):ℝ) = (47:ℝ)/10
      norm_num
    change ((48:Int):ℝ)/((10:Int):ℝ) = (48:ℝ)/10
    norm_num
  change P _ _ = _
  rw [axisHigh,Cert.Ref.PanelB.minus,Cert.Ref.PanelB.scale,e]
  rfl

def score (b : Bool) (k : Token) (i : Fin 3) : Expr :=
  let t := timeCode .whole i
  let z := axis .C
  (1 + t*t*Cert.V.dot z z) *
    (Cert.V.dot (axisHigh b) (run state .C .whole i (some .Q) k) - GateV.costHigh)

def triple (b : Bool) (k : Token) (i : Fin 3) : Expr :=
  if i = 1 then 4*score b k 1-score b k 0-score b k 2 else score b k i

def checkHigh := [false,true].all fun b => (samples true).all fun k =>
  (List.finRange 3).all fun i =>
    if i = 2 then true else Cert.Expr.positive bounds (triple b k i)

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 48000 in
theorem accepted : checkHigh = true := by decide +kernel

def snaps := pulseAt state .C .whole

theorem score_eval (v : PhysicalTest.Point) (b : Bool) (k : Token) (i : Fin 3) :
    eval v (score b k i) = (1 + (Piece.whole.atTime i).val^2 * Spatial.sq (gear v .C)) *
      (shadow v (level b)).val (trace v (snaps i) (some .Q) (target v k)) := by
  let t := eval v (timeCode .whole i)
  change (((1:Int):ℝ)+t*t*Spatial.sq (pt v (axis .C))) *
    (dot (pt v (axisHigh b)) (pt v (run state .C .whole i (some .Q) k)) -
      (shadow v (level b)).c) = _
  unfold t
  rw [Code.eval_time,Code.pt_axis,Int.cast_one,pow_two,Code.eval_run,axis_eq]
  rfl

theorem triple_eval (v : PhysicalTest.Point) (b : Bool) (k : Token) (i : Fin 3) :
    eval v (triple b k i) =
      evaluate (shadow v (level b)) .whole i (Spatial.sq (gear v .C))
        (fun t => trace v (snaps t) (some .Q) (target v k)) := by
  unfold triple evaluate coefficient
  split
  · change ((4:Int):ℝ)*eval v (score b k 1) - eval v (score b k 0) -
      eval v (score b k 2) = _
    rw [score_eval,score_eval,score_eval,Int.cast_ofNat]
  exact score_eval ..

attribute [local irreducible] triple Code.run Cert.Expr.positive

theorem projected_high (box : Cert.Brackets bounds v) (b : Bool) {k : Token}
    (a : InSlice true k) (i : Fin 3) (e : i ≠ 2) :
    0 < evaluate (shadow v (level b)) .whole i (Spatial.sq (gear v .C))
      (fun t => trace v (snaps t) (some .Q) (target v k)) := by
  obtain ⟨l,m,r⟩ := simple v a
  have u := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp accepted b
    (by cases b <;> decide)) _ m) i (by simp)
  rw [ite_eq_right e] at u
  rw [←r,←triple_eval]
  exact Cert.Expr.pos Cert.realRoot box u

end Transit.GateC
end Finish
end
end Bloom.Plan.MeshCert

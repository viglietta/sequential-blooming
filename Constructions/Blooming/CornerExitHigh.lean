import Blooming.CornerApproachWing
import Blooming.CornerExitVBands
import Blooming.EmitPlaneEndState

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

namespace Transit.GateV
open Cert.Ref (Pt)
open Cert.Ref.PanelB (P E)
open Contact (edgeScore stopFoot)
open Code (axis run timeCode)
abbrev Expr := Cert.Ref.X

def axisHigh : Pt := Cert.V.scale Cert.Ref.Tangent.m Cert.Ref.F -
    Cert.Ref.Tangent.L + Cert.V.scale 4 Cert.Ref.Tangent.Y
def costHigh : Expr := Cert.V.dot (Cert.V.scale Cert.Ref.Tangent.m Cert.Ref.F -
    Cert.Ref.Tangent.L) Cert.Ref.Tangent.baseB

def shadow (v : PhysicalTest.Point) : Half := ⟨pt v axisHigh,eval v costHigh⟩

theorem shadow_eq (v : PhysicalTest.Point) (y : V) :
    (shadow v).val y = -(edgeScore v (-4) y) := by
  change dot (P v axisHigh) y - E v costHigh = _
  rw [axisHigh,costHigh,Cert.Ref.PanelB.plus,Cert.Ref.PanelB.dot,
    Cert.Ref.PanelB.minus,Cert.Ref.PanelB.scale,Cert.Ref.PanelB.scale,Cert.Ref.PanelB.nu]
  norm_num [edgeScore,Cert.Ref.PanelB.g,Cert.Ref.PanelB.q,dot]
  ring

def score (k : Token) (i : Fin 3) : Expr :=
  let t := timeCode .whole i
  let z := axis .V
  (1 + t*t*Cert.V.dot z z) *
    (Cert.V.dot axisHigh (run state .V .whole i (some .Q) k) - costHigh)

def triple (k : Token) (i : Fin 3) : Expr :=
  if i = 1 then 4*score k 1-score k 0-score k 2 else score k i

def checkHigh := (samples true).all fun k =>
  (List.finRange 3).all fun i =>
    if k = .inl 4 ∧ i = 0 then true else Cert.Expr.positive bounds (triple k i)

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 48000 in
theorem accepted : checkHigh = true := by decide +kernel

def snaps := pulseAt state .V .whole

theorem score_eval (v : PhysicalTest.Point) (k : Token) (i : Fin 3) :
    eval v (score k i) = (1 + (Piece.whole.atTime i).val^2 * Spatial.sq (gear v .V)) *
      (shadow v).val (trace v (snaps i) (some .Q) (target v k)) := by
  let t := eval v (timeCode .whole i)
  change (((1:Int):ℝ)+t*t*Spatial.sq (pt v (axis .V))) *
    (shadow v).val (pt v (run state .V .whole i (some .Q) k)) = _
  unfold t
  rw [Code.eval_time,Code.pt_axis,Int.cast_one,pow_two,Code.eval_run]
  rfl

theorem triple_eval (v : PhysicalTest.Point) (k : Token) (i : Fin 3) :
    eval v (triple k i) =
      evaluate (shadow v) .whole i (Spatial.sq (gear v .V))
        (fun t => trace v (snaps t) (some .Q) (target v k)) := by
  unfold triple evaluate coefficient
  split
  · change ((4:Int):ℝ)*eval v (score k 1) - eval v (score k 0) -
      eval v (score k 2) = _
    rw [score_eval,score_eval,score_eval,Int.cast_ofNat]
  exact score_eval ..

attribute [local irreducible] triple Code.run Cert.Expr.positive

theorem projected_high (box : Cert.Brackets bounds v) {k : Token}
    (a : InSlice true k) (i : Fin 3) (e : ¬(k = .inl 4 ∧ i = 0)) :
    0 < evaluate (shadow v) .whole i (Spatial.sq (gear v .V))
      (fun t => trace v (snaps t) (some .Q) (target v k)) := by
  obtain ⟨l,m,r⟩ : ∃ l ∈ samples true,
      target v l = target v k ∧ ¬(l = .inl 4 ∧ i = 0) := by
    rcases k with k|⟨b,d,h⟩
    · exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨k,a,rfl⟩),rfl,e⟩
    exact ⟨.inr ⟨b,d,false⟩,List.mem_append_right _ (by cases b <;> cases d <;> decide),
      rfl,by simp⟩
  have u := List.all_eq_true.mp (List.all_eq_true.mp accepted _ m) i (by simp)
  rw [ite_eq_right r.2] at u
  rw [←r.1,←triple_eval]
  exact Cert.Expr.pos Cert.realRoot box u

end Transit.GateV
end Finish
end
end Bloom.Plan.MeshCert

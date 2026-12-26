import Blooming.CornerFinishCode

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

namespace Code
open Cert.Ref (Pt h stop Kc w spin)
open Cert.Ref.Tangent (edge)
open Cert.Ref.Panel (W)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def tick (s : Piece) (i : Fin 3) : Int :=
  let l : Int := if s = .last then 2 else 0
  let r : Int := if s = .first then 2 else 4
  if i = 0 then l else if i = 1 then (l+r)/2 else r
def timeCode (s : Piece) (i : Fin 3) : E := (.integer (tick s i) : E)/4

theorem eval_time (v : PhysicalTest.Point) (s : Piece) (i : Fin 3) :
    eval v (timeCode s i) = (s.atTime i).val := by
  change ((tick s i):ℝ)/((4:Int):ℝ) = _
  cases s <;> fin_cases i <;>
    norm_num [tick,Piece.atTime,Piece.left,Piece.right,Piece.mid,time,Clock.start,Clock.finish]

def action (σ : Trace.Settings) (j : Flag) (t : E) (flag : Flag) (p : Pt) :=
  if flag = .R then p else if flag = j then rotate flag t p else if σ flag then rotate flag 1 p else p

theorem identity (v : PhysicalTest.Point) (z : Flag → ℝ) (flag : Flag) (p : V)
    (a : z flag = 0) : reference v z flag p = p := by
  rw [reference]
  split
  · rw [a,zero_mul]
    simp [turn,denom]
  rw [fold,a,Hinge.initial]

theorem eval_action (v : PhysicalTest.Point) (σ : Trace.Settings) (j : Flag)
    (t : E) (flag : Flag) (p : Pt) :
    pt v (action σ j t flag p) = reference v (pulse σ j (eval v t)) flag (pt v p) := by
  unfold action
  split
  next e =>
    subst flag
    exact (Realize.erase v (pulse σ j (eval v t)) (pt v p)).symm
  next =>
    split
    next g => exact apply_rotate _ _ _ _ _ (by simp [pulse,g])
    next e =>
      split
      next t =>
        apply apply_rotate
        simp [pulse,e,t,eval,Cert.Expr.eval]
      next t => exact (identity _ _ _ _ (by simp [pulse,e,t])).symm

def run (σ : Trace.Settings) (j : Flag) (s : Piece) (i : Fin 3) (a : Label) (k : Token) :=
  (steps a).foldr (action σ j (timeCode s i)) (source k)

theorem eval_run (v : PhysicalTest.Point) (σ : Trace.Settings) (j : Flag)
    (s : Piece) (i : Fin 3) (a : Label) (k : Token) :
    pt v (run σ j s i a k) = trace v (pulseAt σ j s i) a (target v k) := by
  unfold run trace
  generalize steps a = l
  induction l with
  | nil => exact pt_source _ _
  | cons flag l ih =>
    rw [List.foldr_cons,List.foldr_cons,eval_action,ih,eval_time]
    rfl

end Code
end Finish
end
end Bloom.Plan.MeshCert

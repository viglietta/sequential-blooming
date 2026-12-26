import Blooming.CornerFinishPivot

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

structure Pivot where
  point : Fin 30
  normal : Cut

def relativeScore (g : Pivot) (σ : Trace.Settings) (j : Flag) (a : Label)
    (k : Token) (i : Fin 3) : E :=
  let u := axis j
  let f := fun r =>
    let x := timeCode .whole r
    (1+x*x*Cert.V.dot u u)*(Cert.V.dot g.normal.form
      (run σ j .whole r a k-source (.inl g.point)))
  if i = 1 then 4*f 1-f 0-f 2 else f i

theorem eval_score (v : PhysicalTest.Point) (g : Pivot) (σ : Trace.Settings) (j : Flag)
    (a : Label) (k : Token) (i : Fin 3) :
    eval v (relativeScore g σ j a k i) =
    evaluate (anchored g.normal.real (target v (.inl g.point))) .whole i
      (Spatial.sq (gear v j)) (fun r => trace v (pulseAt σ j .whole r) a (target v k)) := by
  let f := fun r =>
    let x := timeCode .whole r
    (1+x*x*Cert.V.dot (axis j) (axis j))*(Cert.V.dot g.normal.form
      (run σ j .whole r a k-source (.inl g.point)))
  have eq (r : Fin 3) : eval v (f r) = (1 + (Piece.whole.atTime r).val^2 *
      Spatial.sq (gear v j)) * (anchored g.normal.real (target v (.inl g.point))).val
      (trace v (pulseAt σ j .whole r) a (target v k)) := by
    let x := eval v (timeCode .whole r)
    change (((1:Int):ℝ)+x*x*Spatial.sq (pt v (axis j))) * dot g.normal.real.w
      (pt v (run σ j .whole r a k)-pt v (source (.inl g.point))) = _
    unfold x
    rw [dot_minus,eval_time,pt_axis,Int.cast_one,pow_two,eval_run,pt_source]
    rfl
  unfold relativeScore evaluate coefficient
  split
  · change ((4:Int):ℝ)*eval v (f 1)-eval v (f 0)-eval v (f 2) = _
    rw [eq,eq,eq,Int.cast_ofNat]
  exact eq i

def Pivot.check (g : Pivot) (σ : Trace.Settings) (j : Flag) (a : Label) :=
  tokens.all fun k => if a ∈ rows k ∧ k ≠ .inl g.point then
    (List.finRange 3).all fun i => Cert.Expr.positive bounds (relativeScore g σ j a k i)
    else true

theorem Pivot.passed (box : Cert.Brackets bounds v) {g : Pivot} (q : g.check σ j a = true) :
    except v σ j a g.normal.real (.inl g.point) := by
  intro k hk ne i
  obtain ⟨z,e,t,r,b⟩ : ∃ z ∈ tokens, rows z = rows k ∧ target v z = target v k ∧
      z ≠ .inl g.point := by
    rcases k with k|⟨b,d,h⟩
    · exact ⟨.inl k,by simp [tokens],rfl,rfl,ne⟩
    exact ⟨.inr ⟨b,d,false⟩,by cases b <;> cases d <;> decide,rfl,rfl,by simp⟩
  have u := List.all_eq_true.mp q z e
  rw [ite_eq_left (And.intro (t.symm ▸ hk : a ∈ rows z) b)] at u
  rw [← r,← eval_score]
  exact Cert.Expr.pos Cert.realRoot box (List.all_eq_true.mp u i (by simp))

end Code
end Finish
end
end Bloom.Plan.MeshCert

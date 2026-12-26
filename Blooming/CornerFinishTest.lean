import Blooming.CornerFinishPulse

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

structure Cut where
  x : Int
  y : Int
  z : Int
  level : Int
  deriving DecidableEq, Repr

def Cut.real (c : Cut) : Half := ⟨(c.x,c.y,c.z),c.level⟩
def Cut.form (c : Cut) : Pt := ⟨.integer c.x,.integer c.y,.integer c.z⟩
def Cut.opposite (c : Cut) : Cut := ⟨-c.x,-c.y,-c.z,-c.level⟩

theorem Cut.neg (c : Cut) : c.opposite.real = c.real.neg := by
  simp [Cut.opposite,Cut.real,Half.neg]

def measure (c : Cut) (σ : Trace.Settings) (j : Flag) (s : Piece) (a : Label)
    (k : Token) (i : Fin 3) : E :=
  let u := axis j
  let x := timeCode s i
  (1 + x*x*Cert.V.dot u u) *
    (Cert.V.dot c.form (run σ j s i a k) - .integer c.level)

def triangle (c : Cut) (σ : Trace.Settings) (j : Flag) (s : Piece) (a : Label)
    (k : Token) (i : Fin 3) : E :=
  let f := measure c σ j s a k
  if i = 1 then 4*f 1-f 0-f 2 else f i

theorem eval_measure (v : PhysicalTest.Point) (c : Cut) (σ : Trace.Settings) (j : Flag)
    (s : Piece) (a : Label) (k : Token) (i : Fin 3) :
    eval v (measure c σ j s a k i) = (1 + (s.atTime i).val^2 * Spatial.sq (gear v j)) *
      c.real.val (trace v (pulseAt σ j s i) a (target v k)) := by
  let x := eval v (timeCode s i)
  change (((1:Int):ℝ) + x*x*Spatial.sq (pt v (axis j))) *
    c.real.val (pt v (run σ j s i a k)) = _
  unfold x
  rw [eval_time,pt_axis,Int.cast_one,pow_two,eval_run]

theorem eval_triangle (v : PhysicalTest.Point) (c : Cut) (σ : Trace.Settings) (j : Flag)
    (s : Piece) (a : Label) (k : Token) (i : Fin 3) :
    eval v (triangle c σ j s a k i) =
      evaluate c.real s i (Spatial.sq (gear v j)) (fun t => trace v (pulseAt σ j s t) a (target v k)) := by
  let f := measure c σ j s a k
  unfold triangle evaluate coefficient
  split
  · change ((4:Int):ℝ) * eval v (f 1) - eval v (f 0) - eval v (f 2) = _
    unfold f
    rw [eval_measure,eval_measure,eval_measure,Int.cast_ofNat]
  exact eval_measure ..

def gridList : List Grid := [⟨false,false,false⟩,⟨false,true,false⟩,
  ⟨true,false,false⟩,⟨true,true,false⟩]
def tokens : List Token := (List.finRange 30).map Sum.inl ++ gridList.map Sum.inr

def check (c : Cut) (σ : Trace.Settings) (j : Flag) (s : Piece) (a : Label) :=
  tokens.all fun k => if a ∈ rows k then
    (List.finRange 3).all fun i => Cert.Expr.positive bounds (triangle c σ j s a k i)
    else true

theorem pass (box : Cert.Brackets bounds v) {c : Cut} (q : check c σ j s a = true) :
    Test v σ j a s c.real := by
  intro k hk i
  obtain ⟨z,e,t,r⟩ : ∃ z ∈ tokens, rows z = rows k ∧ target v z = target v k := by
    rcases k with k|⟨b,d,h⟩
    · exact ⟨_,by simp [tokens],rfl,rfl⟩
    exact ⟨.inr ⟨b,d,false⟩,by cases b <;> cases d <;> decide,rfl,rfl⟩
  have u := List.all_eq_true.mp q z e
  rw [ite_eq_left (t.symm ▸ hk)] at u
  rw [← r,← eval_triangle]
  exact Cert.Expr.pos Cert.realRoot box (List.all_eq_true.mp u i (by simp))

end Code
end Finish
end
end Bloom.Plan.MeshCert

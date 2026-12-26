import Blooming.AngularSmallSenseEnd

namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}
open Spatial PhysicalLock
variable {h : Fine c L} {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}
  {mode : Reading.Phase} {q g : ℝ} {w : Bits v}

namespace Trial
open Cert.Ref (Param Pt X)
open Cert.Ref.Panel (pt eval dot_eval)
open Plan.EmitPlane.Correct (value Settings Ex)
open Cert.Ref.Tangent (Point)

variable (s₀ : Settings) (u : Point)

def ev (a : Correct.Vec) : V := Spatial.vec (Cert.Expr.point Cert.realRoot (Correct.arg s₀ u) a)

theorem lifts (e : X) : value s₀ u (Correct.lift e) = eval u e := by
  induction e with
  | input | integer => rfl
  | add x y a b => exact congrArg₂ (·+·) a b
  | sub x y a b => exact congrArg₂ (·-·) a b
  | mul x y a b => exact congrArg₂ (·*·) a b
  | div x y a b => exact congrArg₂ (·/·) a b
  | neg x a => exact congrArg Neg.neg a
  | sqrt x a => exact congrArg Real.sqrt a

theorem lifted (p : Pt) : ev s₀ u (Correct.vec p) = pt u p := by
  exact Prod.ext (lifts s₀ u p.x) (Prod.ext (lifts s₀ u p.y) (lifts s₀ u p.z))

theorem vector (x y : Correct.Vec) : ev s₀ u (Cert.V.cross x y) =
    cross (ev s₀ u x) (ev s₀ u y) := rfl
theorem scalar (x y : Correct.Vec) : value s₀ u (Cert.V.dot x y) =
    dot (ev s₀ u x) (ev s₀ u y) := rfl
theorem sub (x y : Ex) : value s₀ u (x-y) = value s₀ u x - value s₀ u y := rfl
theorem add (x y : Ex) : value s₀ u (x+y) = value s₀ u x + value s₀ u y := rfl
theorem mul (x y : Ex) : value s₀ u (x*y) = value s₀ u x * value s₀ u y := rfl
theorem knob (i : Correct.Knob) : value s₀ u (Correct.δ i) = s₀ i := rfl
theorem plus (x y : Correct.Vec) : ev s₀ u (x+y) = ev s₀ u x + ev s₀ u y := rfl
theorem scale (x : Ex) (p : Correct.Vec) :
    ev s₀ u (Cert.V.scale x p) = value s₀ u x • ev s₀ u p := rfl

def sensor (z : V) := dot (pt u Cert.Ref.Tangent.Y) z
def edge (z : V) :=
  dot (pt u Cert.Ref.Tangent.L) z - eval u Cert.Ref.Tangent.m * dot (pt u Cert.Ref.F) z -
   (dot (pt u Cert.Ref.Tangent.L) (pt u Cert.Ref.Tangent.baseB) -
    eval u Cert.Ref.Tangent.m*dot (pt u Cert.Ref.F) (pt u Cert.Ref.Tangent.baseB))
def derivative (x : V) := -dot (cross (pt u Cert.Ref.F) (pt u Cert.Ref.Tangent.normal)) x
def predicted := ev s₀ u Correct.probe
def pointA := ev s₀ u Correct.cap

theorem ordinate :
    Correct.readings s₀ u .u = sensor u (predicted s₀ u) - s₀ .ordinate := by
  change value s₀ u Correct.height = _
  rw [Correct.height,sub,scalar,lifted,knob]
  rfl

theorem excess :
    Correct.readings s₀ u .y = edge u (predicted s₀ u) - s₀ .excess := by
  change value s₀ u Correct.excess = _
  simp only [Correct.excess,sub,mul,scalar,lifted,lifts,knob]
  unfold edge predicted
  have eq (a b c : X) : eval u (a-b*c) = eval u a - eval u b * eval u c := rfl
  rw [eq,dot_eval,dot_eval]

theorem velocity :
    Correct.readings s₀ u .h = (s₀ .velocity:ℝ) - derivative u (pointA s₀ u) := by
  change value s₀ u Correct.velocity = _
  rw [Correct.velocity,add,scalar,vector,lifted,lifted,knob,derivative,pointA]
  ring

theorem project :
    predicted s₀ u =
      dot (ev s₀ u Correct.R) (ev s₀ u Correct.V0) • ev s₀ u Correct.arm +
      dot (ev s₀ u Correct.D) (ev s₀ u Correct.V0) • ev s₀ u Correct.leg := by
  rw [predicted,Correct.probe,plus,scale,scale,scalar,scalar]

end Trial
end
end Bloom.Angular.Sense

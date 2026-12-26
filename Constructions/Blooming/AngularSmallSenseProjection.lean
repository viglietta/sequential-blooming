import Blooming.AngularSmallSenseResidual
import Blooming.PanelSignal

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
open Spatial.Panel
variable {a : Fan.Axes} {D : table v} {u : Fin (size v+16) → Time}

variable (v : Fixed) (D : table v) (u : Fin (size v+16) → Time)
abbrev wall := (gate (size v)).succ
abbrev origin := atF (n:=size v) 0 (Nat.zero_le _)
def mapW := D.relative u (wall v) (origin v)
def beam := mapW v D u (D.plane (wall v)) - mapW v D u 0
def gain (a : Fan.Axes) := -dot a.S (beam v D u)
variable (f : Fin (size v+16+1)) (P : V)
def projectW := D.relative u f (wall v) P - D.signed u f (wall v) P • D.plane (wall v)
def gapW (a : Fan.Axes) := gain v D u a * D.signed u f (wall v) P

theorem projection : dot (D.plane (wall v)) (projectW v D u f P) = D.offset (wall v) := by
  rw [projectW,Solid.dot_diff,Corner.mul,show dot _ _ = 1 from D.unit (wall v),
    mul_one,Solid.signed]
  ring

private theorem shift (b : V → V)
    (e : ∀ p q r, b (Spatial.mix p q r) = Spatial.mix (b p) (b q) r)
    (x y : V) (w : ℝ) :
    b (x - w • y) = b x - w • (b y - b 0) := by
  have m : Spatial.mix (x-y) y (1/2) = Spatial.mix x 0 (1/2) := by
    unfold Spatial.mix
    module
  have h := congrArg b m
  rw [e,e] at h
  have k : b (x-y) - b x = -(b y - b 0) := by
    unfold Spatial.mix at h
    linear_combination (norm := module) (2:ℝ) • h
  rw [show x-w • y = Spatial.mix x (x-y) w by unfold Spatial.mix;module,e,Spatial.mix,k]
  module

theorem image :
    mapW v D u (projectW v D u f P) =
      D.relative u f (origin v) P - D.signed u f (wall v) P • beam v D u := by
  have e : mapW v D u (D.relative u f (wall v) P) = D.relative u f (origin v) P := by
    apply (D.action.inject u (D.tree.path (origin v)) _ _).mp
    change D.world u (origin v) _ = D.world u (origin v) _
    rw [mapW,Solid.common,Solid.common,Solid.common]
  rw [projectW,shift (mapW v D u) (D.rel_mix u (wall v) (origin v)),e]
  rfl

theorem reported (a : Fan.Axes) :
    dot a.S (mapW v D u (projectW v D u f P)) =
      dot a.S (D.relative u f (origin v) P) + gapW v D u f P a := by
  rw [image,Solid.dot_diff,Corner.mul,gapW,gain]
  ring

end
end Bloom.Angular.Sense

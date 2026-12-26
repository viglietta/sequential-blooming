import Blooming.PanelMotionRoom
import Blooming.PanelMotionCurve
import Blooming.CornerApproachUpper
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Motion
open Release (carried delta)
open Swivel (pole speed drive feed)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Angular.Sense (mark)
open Scale (eps nu)

open Spatial.Solid (put)
open Finish.Chain (idxP idxR R P Order)
open Pattern (number)
variable {x : Sample} {s : Fin (dim x) → Time}

open Pattern (flag coord)
open Forge (beforeC current chosen)

theorem sets (x : Sample) (y : Bits x.input) :
    Route.set (register x.input) Route.work y =
      toggle (Route.set (register x.input) beforeC y) (flag (register x.input) .C) := by
  conv => rhs; rw [←Pattern.write_view (register x.input) (toggle _ _)]
  rw [Pattern.step_flag,Route.set,Route.set,Pattern.view_write]
  rfl

theorem same (x : Sample) (y : Bits x.input) (i : Fin (dim x)) (e : i ≠ x.specimen.index .C) :
    time.rest (Route.set (register x.input) Route.work y) i =
      time.rest (Route.set (register x.input) beforeC y) i := by
  have a : i ≠ flag (register x.input) .C := e
  rw [sets]
  simp only [Clock.rest,toggle,ite_eq_right a]

theorem registered (x : Sample) (y : Bits x.input) (t : Time) :
    run x (time.rest (Route.set (register x.input) Route.work y)) t =
      put (time.rest (Route.set (register x.input) beforeC y)) (x.specimen.index .C) t := by
  funext i
  unfold run put
  split
  · rfl
  exact same x y i ‹_›

theorem paused (x : Sample) (t : Time) :
    run x (Forge.push x.input (chosen x.input) .z (current x)) t =
      put (frozen (register x.input) (current x) (chosen x.input) beforeC) (x.specimen.index .C) t := by
  funext i
  unfold run frozen Forge.push put
  split
  · rfl
  rename_i e
  rw [same x _ i e]

def Guarded (x : Sample) (u : Fin (dim x) → Time) (z : ℚ) :=
  loaded x u z → ∀ t, Tips x.specimen.body (run x u t)

theorem both {z : ℚ} (p : 0 < z) (h : ∀ u, Working x u → Guarded x u z) :
    Forge.ArrivalTips x := by
  constructor
  · intro y d t _
    obtain ⟨a,b⟩ := Release.initial x y
    erw [←registered x y t]
    apply h _ a _ t
    unfold loaded
    erw [b]
    exact Pass.binary p d
  intro e t _
  erw [←paused x t]
  exact h _ (Working.push x (chosen x.input) .z (current x)) (Pass.frozen_buffer p e) t

end Motion
end
end Bloom.Plan.MeshCert.Accuracy

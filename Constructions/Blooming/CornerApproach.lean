import Blooming.CornerApproachGate
import Blooming.EmitPlaneFinish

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

namespace Transit
open EmitPlane.Instrument.Forge

theorem set_fixed (x : Sample) (σ : Trace.Settings) (y : RegisterState (register x.input)) :
    Fixed x σ (time.rest (Route.set (register x.input) σ y)) := by
  intro j
  change time.rest (Route.set (register x.input) σ y) (flag (register x.input) j) = _
  simp [Route.set,Clock.rest]

theorem frozen_fixed (x : Sample) (σ : Trace.Settings) :
    Fixed x σ (frozen (register x.input) (current x) (chosen x.input) σ) := by
  intro j
  change frozen _ _ _ _ (flag (register x.input) j) = _
  simp [frozen,put,Route.set,Clock.rest]

theorem standard {j : Flag} {y : RegisterState (register x.input)}
    (e : σ j = false)
    (g : Safe x (time.rest (Route.set (register x.input) σ y)) j) :
    (body x).motion.Strict (Route.set (register x.input) σ y) (flag (register x.input) j) :=
  Solid.full_increase ((Pattern.write_flag _ _ _).trans e) g

theorem paused_check (x : Sample) {j : Flag}
    (g : Safe x (frozen (register x.input) (current x) (chosen x.input) σ) j) :
    ∀ z : Time, 0 < z.val →
      LocalAt (register x.input) (body x)
        (frozen (register x.input) (current x) (chosen x.input) σ) (flag (register x.input) j) z :=
  fun z pos y v mov off _ => (split_time _ _).mp g z pos z.property.2 y v mov off

theorem both (b : Away x SmallB.state .b) (d : Away x SmallD.state .d)
    (e : Away x East.state .E) (a : Away x LargeB.state .B)
    (c : ∀ p, Fixed x GateC.state p → TipsAt x p .C → Safe x p .C)
    (r : ArrivalTips x) : EntryOK x ∧ Approach x := by
  have t : Route.read = SmallB.state := by funext f; cases f <;> rfl
  have u : Trace.toggle SmallB.state .b = SmallD.state := by funext f; cases f <;> rfl
  have w : Trace.toggle SmallD.state .d = East.state := by funext f; cases f <;> rfl
  have z : Trace.toggle East.state .E = LargeB.state := by funext f; cases f <;> rfl
  have v : Trace.toggle LargeB.state .B = GateC.state := by funext f; cases f <;> rfl
  have m : beforeC = GateC.state := by funext f; cases f <;> rfl
  unfold ArrivalTips at r
  rw [m] at r
  constructor
  · intro y hy
    simp only [Route.arrive,Route.Turns,t,u,w,z,v]
    exact ⟨standard rfl (b _ (set_fixed x _ y)),standard rfl (d _ (set_fixed x _ y)),
      standard rfl (e _ (set_fixed x _ y)),standard rfl (a _ (set_fixed x _ y)),
      standard rfl (c _ (set_fixed x _ y) (r.1 y hy)),trivial⟩
  intro good
  simp only [Route.arrive,SweepTests,t,u,w,z,v]
  exact ⟨paused_check x (b _ (frozen_fixed x _)),paused_check x (d _ (frozen_fixed x _)),
    paused_check x (e _ (frozen_fixed x _)),paused_check x (a _ (frozen_fixed x _)),
    paused_check x (c _ (frozen_fixed x _) (r.2 good)),trivial⟩

end Transit
end Finish
end
end Bloom.Plan.MeshCert

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open MeshCert.Finish.Transit Filter

theorem entry_pair (u : Stable ArrivalTips) : Stable (fun x => EntryOK x ∧ Approach x) := by
  intro c X g
  filter_upwards [three g.past g.box, fourth g.past g.box, GateC.cleared g.past g.box, u g]
    with i h a b q
  exact MeshCert.Finish.Transit.both h.1 h.2.1 h.2.2 a b q

theorem entry_ok (u : Stable ArrivalTips) : Stable EntryOK :=
  fun g => (entry_pair u g).mono fun _ t => t.1

theorem approach_ok (u : Stable ArrivalTips) : Stable Approach :=
  fun g => (entry_pair u g).mono fun _ t => t.2
end Bloom.Plan.EmitPlane.Instrument.Forge

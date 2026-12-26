import Blooming.PhysicalLockInterface
import Blooming.PhysicalLockCurve
import Blooming.Route

namespace Bloom.PhysicalLock
noncomputable section
open Spatial Logic MachineGraph Reading
variable {m : Nat} {A : Type} [DecidableEq A]
  {t : Test m A} {d : Solid (N t+16)} {r : Rates} {q : Positions t → ℝ} {s c : ℝ}
  {v : PhysicalTest.Point} {τ ε : ℝ}

structure Measurements (v : PhysicalTest.Point) (τ ε s c : ℝ) (t : Test m A)
    (d : Solid (N t+16)) (r : Rates) (q : Positions t → ℝ) : Prop where
  tiny : Scale.Small (scaleBudget t:ℝ) c s
  order : PhysicalTest.OrderCover v τ ε t d
  triangle : PhysicalTest.TriangleCover v τ ε t d
  pins : Pins s t d
  probes : Probes t d r q

theorem Measurements.readings (a : Measurements v τ ε s c t d r q)
    (input : d.Input) (rad : PhysicalTest.Radius v τ ε) : Evidence t r d.motion.Weak q :=
  evidence input a.tiny (PhysicalTest.decode rad input a.order a.triangle) a.pins a.probes

variable {adj : Word m → Word m → Prop} {start finish : Word m}

theorem sound (a : Measurements v τ ε s c t d r q) (input : d.Input)
    (rad : PhysicalTest.Radius v τ ε) (graph : Graph t adj start finish)
    (p : Motion.Success d.motion.Weak) : Walk adj start finish :=
  (walk_iff_edits graph).mpr ((barriers graph.bounds (a.readings input rad)).decode graph p)

theorem equivalence_of_measurements (a : Measurements v τ ε s c t d r q) (input : d.Input)
    (rad : PhysicalTest.Radius v τ ε) (graph : Graph t adj start finish)
    (forward : Route.Forward t d.motion.Strict) :
    (Walk adj start finish ↔ Motion.Success d.motion.Strict) ∧
    (Motion.Success d.motion.Strict ↔ Motion.Success d.motion.Weak) := by
  obtain ⟨p,u,w⟩ := equivalence graph (Route.deployment t forward)
    (barriers graph.bounds (a.readings input rad)) d.safe
  exact ⟨p.trans u,w⟩

end
end Bloom.PhysicalLock

import Blooming.ExamplePlan
import Blooming.PlanModel

namespace Bloom.Compact.Example
open Logic (Word)
open SingleCut.Marked (incoming inflow valid)
variable {n : Nat}

open Spatial Search
variable (x y : Word n)

theorem blocked (ne : x ≠ y) {d : Solid (hingeCount x y)}
    (h : Barriers (register x y) d.motion) (mode : Mode) :
    ¬ Motion.Success (Search.legal d mode) := by
  intro p
  have weak : Motion.Success d.motion.Weak := by
    cases mode
    · exact d.motion.success_weak d.safe p
    · exact p
  exact ne ((puzzle x y).mp (h.decode (graph _ _ _ (good x) (good y)) weak))

abbrev Realization := Model (parallel n) (orient x) (orient y) (good x) (good y)
noncomputable abbrev timePoint := instant _ _ _ (good x) (good y)

variable (s : Realization x y)

theorem sizes : s.supplied.sequence.length = 38*n + 33 ∧
    s.drawing.vertices.length = 76*n + 62 := by
  refine ⟨instruction_count x y,?_⟩
  rw [s.counts.2,size]
  omega

theorem complete (mode : Mode) : Target.Wins s.supplied.drawing mode ↔ x = y :=
  (s.answer mode).symm.trans ((reach_iff _ _ _ (good x) (good y)).trans (puzzle x y))

theorem selector_counts (mode : Mode) (k : Nat) :
    Meter (parallel n) (orient x) (orient y) s.body mode k ↔ x = y ∧ 3 ≤ k ∧ k%2 = 1 :=
  (physical _ _ _ (good x) (good y) s.block s.free mode k).trans
    ((spectrum _ _ _ (good x) (good y) k).symm.trans (feasible x y k))

theorem opening : s.body.Net ∧
    Plan.Runs s.body (index x y) (timePoint x y) (time.rest (folded _)) (time.rest (flat _))
      (emitted x y) ∧
    s.body.Paused (index x y) (timePoint x y) (time.rest (folded _)) (time.rest (flat _))
      (38*n+33) ∧
    ∀ l, s.body.Segments (time.rest (folded _)) (time.rest (flat _)) l → 38*n+33 ≤ l := by
  have p := s.runs.paused
  have le := s.optimal
  rw [← instruction_count x y]
  exact ⟨p.net,s.runs,p,le⟩

end Bloom.Compact.Example

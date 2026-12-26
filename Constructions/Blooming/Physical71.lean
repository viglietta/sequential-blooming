import Blooming.Hull71
import Blooming.IntegerOpening
import Blooming.Example

namespace Bloom.Hull71
open Plan.IntegerHull Pattern Spatial
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem ready : data.ready = true := by exact rfl

def body : Solid 70 := signs.body

theorem admissible : body.Input ∧ Search.Represents data.raw.packet body :=
  ⟨signs.input,signs.correct⟩

theorem size : signs.shape.points.length = 138 ∧ (signs.shape.points.map Target.real).Nodup ∧
    ∀ x, x ∈ signs.shape.points.map Target.real ↔ body.vertex x :=
  ⟨signs.shape.cardinality.1,signs.shape.cardinality.2,signs.shape.exactList⟩

theorem leaf_turns (j : Pattern.Hinge 54) (h : some j ∈ leaves 54) :
    body.motion.Strict (folded _) (idx j) := Data.seven_strict signs h

theorem first_two : body.motion.Strict (folded _) (Data.hingeZ 54) ∧
    body.motion.Strict (toggle (folded _) (Data.hingeZ 54)) (Data.hingeW 54) :=
  ⟨Data.z_strict signs,Data.w_strict verified ready⟩

theorem actual_indices : body.motion.Strict (folded _) 64 ∧
    body.motion.Strict (toggle (folded _) 64) 69 := first_two

open Compact.Example
theorem verified_prefix :
    (emitted left right).take 2 = [Data.hingeZ 54,Data.hingeW 54] ∧
    ∃ q, Count (Motion.Arc body.motion.Strict) (fun _ _ => 1) (folded _) q 2 := by
  refine ⟨?_,_,.step ⟨_,rfl,first_two.1⟩ (.step ⟨_,rfl,first_two.2⟩ (.stay _))⟩
  rfl
end
end Bloom.Hull71

import Blooming.ExampleModel

namespace Bloom.Compact.Example
open Logic (Word)
open SingleCut.Marked (incoming inflow valid)
variable {n : Nat}

def left : Word 1 := fun _ => false
def right : Word 1 := fun _ => true

theorem apart : left ≠ right := fun h => Bool.false_ne_true (congrFun h 0)

theorem two_and :
    parallel 1 = [.andNode (0,false) (1,false) (2,false),
                  .andNode (0,true) (1,true) (2,true)] ∧
    Nat.card (Orientation 1) = 2 ∧
    Nat.card {p : Orientation 1 × Orientation 1 // accepted p} = 2 ∧
    Nat.card {p : Orientation 1 × Orientation 1 // ¬ accepted p} = 2 :=
  ⟨rfl,orientations 1,classification 1⟩

theorem frozen_pair :
    valid (parallel 1) (orient left) ∧ valid (parallel 1) (orient right) ∧
    ¬ SingleCut.Reach (reversal (parallel 1)) (orient left) (orient right) ∧
    ¬ Puzzle (register left right) ∧
    ∀ k, ¬ Logic.FeasibleCount (register left right) k := by
  have fail : ¬ Puzzle (register left right) := fun p => apart ((puzzle ..).mp p)
  exact ⟨good _,good _,fun w => fail ((reach_iff _ _ _ (good _) (good _)).mp w),
    fail,fun k p => apart ((feasible left right k).mp p).1⟩

theorem emitted_71 :
    Logic.N (register left right) = 54 ∧ hingeCount left right = 70 ∧
    (emitted left right).length = 71 ∧ (index left right).val = 10 ∧
    (∀ i : Fin (hingeCount left right), (emitted left right).count i =
      if i = index left right then 2 else 1) ∧
    0 < (pause left right : ℝ) ∧ (pause left right : ℝ) < 1 :=
  ⟨data_size _ _,hinge_size _ _,instruction_count _ _,index_value _ _,
    multiplicity _ _,interior _ _⟩

open Spatial

theorem physical_71 (s : Realization left right) :
    s.body.Net ∧ s.drawing.vertices.length = 138 ∧ s.supplied.sequence.length = 71 ∧
    Plan.Runs s.body (index left right) (timePoint left right)
      (time.rest (folded _)) (time.rest (flat _)) (emitted left right) ∧
    s.body.Paused (index left right) (timePoint left right)
      (time.rest (folded _)) (time.rest (flat _)) 71 ∧
    (∀ l, s.body.Segments (time.rest (folded _)) (time.rest (flat _)) l → 71 ≤ l) ∧
    ∀ mode, ¬ Target.Wins s.supplied.drawing mode := by
  obtain ⟨net,p,q,lo⟩ := opening left right s
  have count := sizes left right s
  exact ⟨net,count.2,count.1,p,q,lo,fun mode w => apart ((complete left right s mode).mp w)⟩

end Bloom.Compact.Example

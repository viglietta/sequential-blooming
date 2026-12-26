import Blooming.AngularSmallCriterion
import Blooming.Physical71

namespace Bloom.Hull71
open Compact Compact.Example Pattern Plan.IntegerHull
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def fee := Spare.weight (register left right) (spare 3 (parallel 1).length)

theorem fee_pos : 1 ≤ fee :=
  Nat.le_trans (by decide : 1 ≤ 2) (filler_size (parallel 1) (orient left) (orient right))

theorem angular_check : Angular.smallCheck data 10 fee = true := by exact rfl

theorem angular_small :
    (Spare.weight (register left right) (spare 3 (parallel 1).length) : ℝ) *
      (AngleFraction.selectorTangent (register left right) body)^2 ≤ 1/4 :=
  (Angular.check_iff signs 10 fee fee_pos).mp angular_check

end Bloom.Hull71

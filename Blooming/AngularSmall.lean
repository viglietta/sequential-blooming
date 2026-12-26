import Blooming.AngularSmallLimit
import Blooming.AngularSmallWeight
import Blooming.AngularSmallTravel
import Blooming.AngularSmall71

namespace Bloom.Angular
open Compact Compact.Emit Pattern Plan Logic
noncomputable section

theorem selector_check (d : Fixed) {h : IntegerHull.Data (N (register d))}
    (s : h.raw.Signs) :
    smallCheck h (coord (register d) .z) (Spare.weight (register d) (spare d.m d.G.length)) = true ↔
      (Spare.weight (register d) (spare d.m d.G.length) : ℝ) *
      (AngleFraction.selectorTangent (register d) s.body)^2 ≤ 1/4 :=
  check_iff s _ _ (Nat.le_trans (by decide : 1 ≤ 2) (ready d).enough)

theorem calibrated (d : Fixed) {r : Raw (N (register d))} (s : r.Signs)
    (small : (Spare.weight (register d) (spare d.m d.G.length) : ℝ) *
      (AngleFraction.selectorTangent (register d) s.body)^2 ≤ 1/4) :
    ∀ z : Spatial.Time, (timeAt d s.table).val ≤ z.val →
    Plan.Good (register d) (stop d.b) (spare d.m d.G.length) (finalBits d.G d.a d.b)
      .ordinary z.val ∧
    (z.val = (timeAt d s.table).val →
    Plan.Good (register d) (stop d.b) (spare d.m d.G.length) (finalBits d.G d.a d.b)
      .entry z.val) := fun z start =>
  AngleFraction.clears (rules d).bounds (ready d)
    (AngleFraction.positive s.input (coord (register d) .z)) small start z.property.2

end
end Bloom.Angular

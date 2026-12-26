import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish
open Trace (Flag)
namespace PostD

def state (k : Flag) := decide (k ∉ [.D,.A,.G,.a])

def hints : List Band :=
  [⟨[some .D,some .d],
    [some .A,some .C,some .E,some .G,some .P,some .T,some .Z,some .a,some .b,some .Q,some .V,some .R],
    .whole,⟨1334494931,10000000000,733101014,3666132331748⟩⟩,
   ⟨[some .d],
    [some .B],
    .whole,⟨1344509972,10000000000,657988205,3454494500308⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .D = true := by
  apply List.all_eq_true.mp
  decide +kernel

end PostD
end Bloom.Plan.MeshCert.Finish

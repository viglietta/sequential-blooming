import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish
open Trace (Flag)
namespace PostA

def state (k : Flag) := decide (k ∉ [.A,.G,.a])

def hints : List Band :=
  [⟨[some .A],
    [some .B,some .D,some .E,some .Z,some .b,some .d],
    .whole,⟨-9771178534,10000000000,858812136,32424609904⟩⟩,
   ⟨[some .A],
    [some .T,some .Q,some .V],
    .whole,⟨10000000000,10000000000,4768673631,51530318343⟩⟩,
   ⟨[some .G,some .a],
    [some .C,some .P,some .T,some .Z,some .Q,some .V,some .R],
    .whole,⟨10000000000,0,4893888618,346935611780⟩⟩,
   ⟨[some .G],
    [some .B,some .D,some .E,none,some .b,some .d],
    .whole,⟨-2360679775,10000000000,0,49032522475⟩⟩,
   ⟨[some .a],
    [some .D,some .E,some .b,some .d],
    .whole,⟨-10000000000,10000000000,-704665009,-7001769461993⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .A = true := by
  apply List.all_eq_true.mp
  decide +kernel

end PostA
end Bloom.Plan.MeshCert.Finish

import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish
open Trace (Flag)
namespace PostG

def state (k : Flag) := decide (k ∉ [.G,.a])

def hints : List Band :=
  [⟨[some .G,some .a],
    [some .B,some .D,some .E,none,some .P,some .Z,some .b,some .d,some .R],
    .whole,⟨-10000000000,10000000000,0,207705098313⟩⟩,
   ⟨[some .G,some .a],
    [some .C,some .T,some .Q,some .V],
    .whole,⟨10000000000,-10000000000,4893888618,346935611780⟩⟩,
   ⟨[some .a],
    [some .A],
    .whole,⟨-10000000000,10000000000,-745355992,924891597183⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .G = true := by
  apply List.all_eq_true.mp
  decide +kernel

end PostG
end Bloom.Plan.MeshCert.Finish

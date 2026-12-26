import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish
open Trace (Flag)
namespace PostL

def state (k : Flag) := decide (k ∉ [.a])

def hints : List Band :=
  [⟨[some .a],
    [some .A,some .B,some .D,some .E,none,some .P,some .Z,some .b,some .d,some .R],
    .whole,⟨-10000000000,10000000000,-745355992,924891597183⟩⟩,
   ⟨[some .a],
    [some .C,some .T,some .Q,some .V],
    .whole,⟨10000000000,0,4893888618,1295951205209⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .a = true := by
  apply List.all_eq_true.mp
  decide +kernel

end PostL
end Bloom.Plan.MeshCert.Finish

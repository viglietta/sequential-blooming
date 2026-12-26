import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish
open Trace (Flag)
namespace PostP

def state (k : Flag) := decide (k ∉ [.P,.T,.D,.A,.G,.a])

def hints : List Band :=
  [⟨[some .C,some .T,some .V],
    [some .d],
    .whole,⟨-1493960116,10000000000,-2646197810,-1830953055781⟩⟩,
   ⟨[some .P,some .R],
    [some .d],
    .whole,⟨-10000000000,-10000000000,-10000000000,-1318333333339⟩⟩,
   ⟨[some .P,some .R,some .C],
    [some .B,some .D,some .E,some .G,some .a,some .b],
    .whole,⟨-3549424998,10000000000,-473256666,-17679430493⟩⟩,
   ⟨[some .T,some .V,some .Q],
    [some .A,some .B,some .D,some .E,some .G,none,some .Z,some .a,some .b],
    .whole,⟨-1769401238,10000000000,-580389269,-2347⟩⟩,
   ⟨[some .Q],
    [some .d],
    .first,⟨138991499,10000000000,-1885937881,-743183175849⟩⟩,
   ⟨[some .Q],
    [some .d],
    .last,⟨-10000000000,1867502102,-7362889361,-6511766631366⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .P = true := by
  apply List.all_eq_true.mp
  decide +kernel

end PostP
end Bloom.Plan.MeshCert.Finish

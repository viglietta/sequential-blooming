import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish
open Trace (Flag)
namespace PostT

def state (k : Flag) := decide (k ∉ [.T,.D,.A,.G,.a])

def hints : List Band :=
  [⟨[some .T],
    [some .A,some .B,some .D,some .E,some .G,none,some .P,some .Z,some .a,some .b,some .d,some .V,some .R],
    .whole,⟨-10000000000,-10000000000,1906005580,5045827656481⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .T = true := by
  apply List.all_eq_true.mp
  decide +kernel

end PostT
end Bloom.Plan.MeshCert.Finish

import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish.Transit
open Trace (Flag)

namespace GateV

def state (j : Flag) := decide (j ∈ [.Z,.Q,.b,.d,.E,.B,.C,.R,.guard])

def hints : List Band :=
  [⟨[some .V],[none,some .A,some .a,some .B,some .b,some .P,some .R,some .D,some .E,some .G,some .Z,some .T],.whole,⟨-168361932,10000000000,-1117769691,-65692⟩⟩,
   ⟨[some .V],[some .d],.whole,⟨10000000000,-10000000000,-10000000000,-16792601135787⟩⟩,
   ⟨[some .Q],[none,some .A,some .P,some .R,some .D,some .G,some .d],.whole,⟨10000000000,3774121505,-2038515538,-34350⟩⟩,
   ⟨[some .Q],[some .b,some .E],.whole,⟨-2780155781,10000000000,-40861909,-1662649035673⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .V = true := by
  apply List.all_eq_true.mp
  decide +kernel

end GateV

end Bloom.Plan.MeshCert.Finish.Transit

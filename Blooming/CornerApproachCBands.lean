import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish.Transit
open Trace (Flag)

namespace GateC

def state (j : Flag) := decide (j ∈ [.Z,.Q,.b,.d,.E,.B,.guard])

def hints : List Band :=
  [⟨[some .C,some .T,some .V],[some .B,some .b,some .E,some .d],.whole,⟨-10000000000,-4070618774,-6306474733,-9638615047339⟩⟩,
   ⟨[some .T],[none,some .A,some .P,some .R,some .D,some .G,some .Z],.whole,⟨10000000000,10000000000,-2582524301,45131544917⟩⟩,
   ⟨[some .V],[none,some .A,some .a,some .P,some .R,some .D,some .G,some .Z],.whole,⟨-131574859,10000000000,-873537071,-27940⟩⟩,
   ⟨[some .Q],[none,some .A,some .P,some .R,some .D,some .G,some .d],.whole,⟨10000000000,2162217640,-1897669560,-27171⟩⟩,
   ⟨[some .Q],[some .Z],.whole,⟨10000000000,92352216,10000000000,776823⟩⟩,
   ⟨[some .Q],[some .b,some .E],.whole,⟨-10000000000,-10000000000,-146977047,-5980416806616⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .C = true := by
  apply List.all_eq_true.mp
  decide +kernel

end GateC

end Bloom.Plan.MeshCert.Finish.Transit

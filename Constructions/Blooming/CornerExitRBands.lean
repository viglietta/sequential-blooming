import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish.Transit
open Trace (Flag)

namespace GateR

def state (j : Flag) := decide (j ∈ [.Z,.Q,.b,.d,.E,.B,.C,.guard])

def hints : List Band :=
  [⟨[some .C,some .T,some .R,some .V],[some .B,some .b,some .E,some .d],.whole,⟨-10000000000,10000000000,-9096612158,-10966804087547⟩⟩,
   ⟨[some .T,some .V],[none,some .A,some .a,some .P,some .D,some .G,some .Z],.whole,⟨-131574859,10000000000,-873537071,-19487⟩⟩,
   ⟨[some .Q],[none,some .A,some .P,some .D,some .G,some .d],.whole,⟨10000000000,2771826017,-2038515538,-34350⟩⟩,
   ⟨[some .Q],[some .Z],.whole,⟨10000000000,10000000000,10000000000,777306⟩⟩,
   ⟨[some .Q],[some .b,some .E],.whole,⟨-10000000000,10000000000,-146977047,-5980416806616⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .R = true := by
  apply List.all_eq_true.mp
  decide +kernel

end GateR

end Bloom.Plan.MeshCert.Finish.Transit

import Blooming.CornerFinishBand

namespace Bloom.Plan.MeshCert.Finish.Transit
open Trace (Flag)

namespace SmallB

def state (j : Flag) := decide (j ∈ [.Z,.Q,.guard])

def hints : List Band :=
  [⟨[some .b],[some .Z,some .Q],.whole,⟨-10000000000,-1954823158,1975934325,247232555768⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .b = true := by
  apply List.all_eq_true.mp
  decide +kernel

end SmallB

namespace SmallD

def state (j : Flag) := decide (j ∈ [.Z,.Q,.b,.guard])

def hints : List Band :=
  [⟨[some .d],[some .Z,some .Q,some .b],.whole,⟨-5497733095,-10000000000,587780619,9010238866⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .d = true := by
  apply List.all_eq_true.mp
  decide +kernel

end SmallD

namespace East

def state (j : Flag) := decide (j ∈ [.Z,.Q,.b,.d,.guard])

def hints : List Band :=
  [⟨[some .E],[some .Z,some .Q],.whole,⟨-10000000000,0,1799162378,54280225313⟩⟩,
   ⟨[some .E],[some .b,some .d],.whole,⟨10000000000,-10000000000,-2728790681,-6489598559160⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .E = true := by
  apply List.all_eq_true.mp
  decide +kernel

end East

namespace LargeB

def state (j : Flag) := decide (j ∈ [.Z,.Q,.b,.d,.E,.guard])

def hints : List Band :=
  [⟨[some .B,some .b,some .E],[some .Z,some .Q,some .d],.whole,⟨5000000000,10000000000,0,1970000000000⟩⟩]

set_option maxHeartbeats 180000000
set_option maxRecDepth 64000

theorem verified : ∀ u ∈ hints, u.passed state .B = true := by
  apply List.all_eq_true.mp
  decide +kernel

end LargeB

end Bloom.Plan.MeshCert.Finish.Transit

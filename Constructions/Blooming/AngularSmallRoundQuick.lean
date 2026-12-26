import Blooming.AngularSmallRoundSeam
import Blooming.EmitPlaneSetup

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Compact.Emit Angular.Fan Angular.Fan.Round
noncomputable section

def align (c : ℚ) (v : Fixed) (d : Setup) (h : ℚ) : Setup :=
  let x := half (build c v d) h
  {d with cot := cot x,csc := csc x}

end
end Bloom.Plan.EmitPlane.Instrument

import Blooming.RadicalBits
import Bridge.GateAdvanceData

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit

def route (l : List Port) : Word := l.flatMap (fun p => Wire.dir p [])

def label : Label → Word
  | .lit b => [false,b]
  | .op m => [true,m]
  | .cond => []

structure Fast (o : Word → Oracle) where
  run : Word → Word
  poly : PolyTime run
  ok : ∀ w l bits, run (pairWords w (pairWords (route l) bits)) =
    label (o w l (Controller.value bits))

end Bloom.Search.RealSpace.Radical.Bits.Machine

import Blooming.Final
import Blooming.FeasibleSpace

namespace Bloom.Final

theorem conditional_single (geometry : Geometry)
    (real : Bridge.TapeSpace.InPSPACE Search.Binary.Language) : Target.Goal :=
  Target.conditional (reduction geometry) (Search.Binary.upper_of_single real)

end Bloom.Final

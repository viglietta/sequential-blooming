import Blooming.UniformSignScalar
import Blooming.SweepRead
import Blooming.RealSpaceCoefficientCost

namespace Bloom.Search.Binary.Turn

structure Job where
  n : Nat
  d : Target.Drawing n
  s : Pose n
  i : Fin n

def Job.word (j : Job) := code j.d.word j.s (toggle j.s j.i)

end Bloom.Search.Binary.Turn

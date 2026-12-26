import Blooming.OnceGeoSetup
import Blooming.OnceGeoReplay

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM <| Bloom.OnceGeo.Compiler.check `Bloom.OnceGeo.template

namespace Bloom.OnceGeo
open Compact.Emit

theorem physical :
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ v, Physical v (swap v) (f (encode v)) :=
  Retargeted.Bloom.OnceGeo.template

end Bloom.OnceGeo

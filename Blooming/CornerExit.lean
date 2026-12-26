import Blooming.CornerExitPath
import Blooming.EmitPlaneVerticalSafe

namespace Bloom.Plan.EmitPlane.Instrument.Forge

theorem exit_ok : Stable ExitOK :=
  exit_from (fun g => MeshCert.Accuracy.Wall.low g)

end Bloom.Plan.EmitPlane.Instrument.Forge

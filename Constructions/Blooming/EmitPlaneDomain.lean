import Blooming.EmitPlaneConstants

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

open Cert.V

def wall := unit (⟨25,-10,-2⟩ : Pt)
def axial := norm E0 * dot wall E0 / dot (wall + normal) E0

set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

theorem axial_valid : Valid axial := by unfold Valid; decide +kernel

theorem probe_valid (i : Axes.Slot) : Valid (Axes.probes i) := by
  unfold Valid
  cases i <;> decide +kernel

end
end Bloom.Plan.EmitPlane.Reference

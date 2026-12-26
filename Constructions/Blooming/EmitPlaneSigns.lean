import Blooming.EmitPlaneBox
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Cert (Expr)
open MeshCert (old)
def lower : Face 1 → Key
  | none => none
  | some (.inl j) => some j
  | _ => none

def labels := none :: (List.finRange 16).map (fun i => some (named i))
def triple (i : Fin 29) : Key × Key × Key :=
  let z := old 1 i
  (lower z.1,lower z.2.1,lower z.2.2)

def pass (i : Fin 29) (w : Key) :=
  let (a,b,c) := triple i
  decide (w ∈ [a,b,c]) || (decide [a,b,c,w].Nodup && check a b c w)

set_option maxRecDepth 8192
set_option maxHeartbeats 48000000
theorem passing (i : Fin 29) : labels.all (pass i) = true := by
  fin_cases i <;> decide +kernel

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

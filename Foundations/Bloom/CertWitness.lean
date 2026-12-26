import Bloom.CertAll

namespace Bloom.Cert.Ref.Sweep
open Collapsed

def Key.starts (k : Key) := localSide k.stage k.moving k.hinge
def Key.rests (k : Key) := localSide k.stage k.fixed (parent k.hinge)

def Key.seen (k : Key) (i : Nat) :=
  (k.starts.any fun p => p.tag == some i) && (k.rests.any fun p => p.tag == some i)

def Key.witnessed (k : Key) :=
  (k.labels.all fun i => k.seen i && (k.lo.isNone || keeps k.hinge i)) &&
  (k.remaining.all fun i => k.seen i && keeps k.hinge i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem witnesses : proved.all Key.witnessed = true := by decide +kernel

end Bloom.Cert.Ref.Sweep

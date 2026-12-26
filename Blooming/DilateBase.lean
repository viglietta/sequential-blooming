import Blooming.Target

namespace Bloom.Dilate
open Spatial Target
variable {n : Nat}

def point (z : ℚ) (p : PointQ) : PointQ := (z * p.1, z * p.2.1, z * p.2.2)

def packet (z : ℚ) (r : Search.Packet n) : Search.Packet n where
  tree := r.tree
  data x := match x with
    | .inl _ => r.data x
    | .inr _ => z * r.data x

end Bloom.Dilate

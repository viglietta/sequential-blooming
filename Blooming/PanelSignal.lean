import Blooming.AngularSmallSenseScale
import Blooming.AngularSmallSenseLoad
import Blooming.PanelStrip
import Blooming.AngularSmallSeedProfile

namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Spatial Spatial.Panel
variable {v : Fixed} {c : ℚ} {p : Probe}

def remaining (s : Fin (size v+16) → Time) (i : Fin (size v)) := 1 - (s (hinge i)).val

def Signal (c : ℚ) (v : Fixed) (p : Probe) (a : Fan.Axes) (d : Solid (size v+16)) :=
  ∀ (s : Fin (size v+16) → Time) (x : V),
    dot (d.plane (gate (size v)).succ) x = d.offset (gate (size v)).succ →
    |dot a.R x| ≤ 5000 → |dot a.D x| ≤ 5000 →
    ∃ y : V, Panel.place d s (gate (size v)).succ x = Panel.place d s (atF 0 (Nat.zero_le _)) y ∧
      |dot a.R (y-x)| ≤ 20000000 * (τ c v)^6 ∧
      |dot a.D (y-x)| ≤ 20000000 * (τ c v)^6 ∧
      |dot a.S y - response c v p (remaining (v:=v) s) (dot a.R x) (dot a.D x) +
        (1-(s (gate (size v))).val) * Scale.kappa (τ c v) * (dot a.R x - 830)| ≤
        20000000 * (τ c v)^6

end
end Bloom.Angular.Sense

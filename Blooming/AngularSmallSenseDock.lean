import Blooming.EmitPlaneScan
import Blooming.AngularSmallSensePose
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

namespace Dock

variable (x : Sample) (r : stages x.input) (i : Fin (dim x))

abbrev Survey (z : ℚ) := Scan22 x (Trial.base z x.input) r i

set_option genInjectivity false
set_option genSizeOfSpec false
structure Incoming (f : Angular.Sense.Fine z (allowance z)) (K : ℝ) where
  scan : Survey x r i z
  at_end : Match x r i z K (scan.w 1)
  arc : Angular.Sense.Arc f x.input (fun u => scan.q 1 - scan.q (1-u))
    (fun u => scan.g (1-u) - scan.g 1) (travel z x.input / 100) 850
  upper : arc.a ≤ 2000
  moderate : arc.b ≤ allowance z

structure Outgoing (f : Angular.Sense.Fine z (allowance z)) where
  scan : Survey x r i z
  arc :
    let q := fun u => scan.q u - scan.q 0
    let g := fun u => scan.g u - scan.g 0
    Angular.Sense.Arc f x.input q g (Angular.Sense.mark z x.input * 73 / 100000) 850 ⊕
      Angular.Sense.Arc f x.input q g (Angular.Sense.mark z x.input/100) 79

open Trace (Permitted Prep StartTest Opens Compute Release)

structure Visits (x : Sample) (f : Angular.Sense.Fine z (allowance z)) (K : ℝ) : Prop where
  folded : ∀ r i, let s := Angular.Sense.flags x.input r;
    let t := Angular.Sense.flags x.input (Bloom.toggle r i);
    Prep s → s .Q = true → s .guard = false → StartTest s t →
    ∃ j, Aligned x r i z K j
  incoming : ∀ r i, let s := Angular.Sense.flags x.input r;
    let t := Angular.Sense.flags x.input (Bloom.toggle r i);
    Permitted s t → Prep s → StartTest s t → s .Q = true → s .guard = true →
    Nonempty (Incoming x r i f K)
  over : ∀ r i, let s := Angular.Sense.flags x.input r;
    let t := Angular.Sense.flags x.input (Bloom.toggle r i);
    Permitted s t → Prep s → s .Q = true → s .guard = true →
    (Opens s t .P ∨ (Opens s t .C ∧ s .R = true)) →
    ∃ m : Outgoing x r i f, Aligned x r i z K (m.scan.w 0)
  release : ∀ r i, let s := Angular.Sense.flags x.input r;
    let t := Angular.Sense.flags x.input (Bloom.toggle r i);
    Permitted s t → Compute s → Release s t →
    ∃ m : Outgoing x r i f, m.scan.w 0 = time.start

end Dock
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.AngularSmallSenseStates
import Blooming.AngularSmallSenseCaps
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

def nominal (v : Compact.Emit.Fixed) (r : stages v) : stages v :=
  fun j => if j = Angular.Sense.on v .R then false
    else if j = Angular.Sense.on v .C then true else r j

def center := time.rest (nominal x.input r)

def prefixQ (u : Fin (dim x) → Time) := (body x).world u (origin x.input)

def Offset (v : Compact.Emit.Fixed) (z : ℚ) (K : ℝ) (a b : V → V) :=
  ∃ m : V, |m.1| ≤ K * (τ z v)^6 ∧ |m.2.1| ≤ K * (τ z v)^6 ∧
     |m.2.2| ≤ K * (τ z v)^6 ∧ ∀ p, a p = b p + m

def Aligned (z : ℚ) (K : ℝ) (t : Time) :=
  Offset x.input z K (prefixQ x (time.sweep r i t)) (prefixQ x (center x r))

structure Match (z : ℚ) (K : ℝ) (t : Time) : Prop where
  same : Aligned x r i z K t
  prior : ∀ d : ℝ, 0 ≤ d → d ≤ 100 * nu (cap x.input) (τ z x.input) →
    ∃ j : Time, Offset x.input z K (prefixQ x (time.sweep r i j))
      (fun p => turn (Cert.Ref.Panel.pt Reference.truth Cert.Ref.F) (-d) (prefixQ x (center x r) p))

variable (z : ℚ) (K : ℝ)
def Nearby (u : Fin (dim x) → Time) :=
  ∃ t, Trend.Viewing x t ∧ Offset x.input z K (prefixQ x u) (prefixQ x t)

structure Monitoring (u : Fin (dim x) → Time) : Prop where
  nearby : Nearby x z K u
  base : Base x u
  top : u (x.specimen.index .B) = time.finish

theorem observed {u : Fin (dim x) → Time} (h : Station x u) (k : 0 ≤ K) :
    Monitoring x z K u := by
  have e : 0 ≤ K * (τ z x.input)^6 := mul_nonneg k (by positivity)
  refine ⟨⟨u,h.view,0,?_,?_,?_,fun _ => (add_zero _).symm⟩,h.base,h.top⟩
  all_goals simpa using e

end Dock
end
end Bloom.Plan.MeshCert.Accuracy

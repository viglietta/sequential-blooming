import Blooming.AngularSmallSenseQBlock
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

namespace Dock
open ReturnQ
variable {r : stages x.input} {K : ℝ}

theorem holds (m : Stock f x K) (v : Visits x f K)
    (b : ∀ r : stages x.input, Trace.Compute (Angular.Sense.flags x.input r) →
      Trend.Early x r (instant f x.input) (allowance z)) :
    Holds f x.input (Angular.Sense.panel z x.input) (body x) := by
  constructor
  · intro r i p q g t
    obtain ⟨j,d⟩ := v.folded r i p q g t
    exact Launch.obstruct ⟨p,t,q⟩ m.toStable g d
  · intro r c
    exact m.toBench.remove c
  intro r k
  exact ⟨frame x r,shift_bound m.toBench k,(b r k).1.pause,possible m.toBench k (b r k)⟩

end Dock
namespace Trend
open Reference (truth)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {K : ℝ}

theorem reverse_samples (h : Trend ℱ c X truth) (k : 0 ≤ K) :
    ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)),
      Dock.Visits (X i) f K →
      Holds f (X i).input (Angular.Sense.panel (c i) (X i).input) (body (X i)) ∧
      Samples f (X i).input (Angular.Sense.panel (c i) (X i).input)
        (body (X i)) (registerTip (c i) (X i)) := by
  filter_upwards [h.stability k,h.rated,h.pressures k,h.earliest] with i m a y b f v
  have j : Dock.Stock f (X i) K := ⟨m f,a,fun {_} u => y _ u f⟩
  exact ⟨Dock.holds j v (fun r t => b r t f),Dock.samples j v⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

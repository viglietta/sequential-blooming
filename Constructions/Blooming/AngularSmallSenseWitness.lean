import Blooming.AngularSmallSenseAssembly
import Blooming.EmitPlaneFinish
import Blooming.PanelSwivelComplete
import Blooming.Realize
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Pattern Angular.Sense.Local
open Reference (truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

namespace Trend

theorem reverse_evidence (h : Trend ℱ c X truth)
    (u : ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Swivel.Lift (X i) f) :
    ∀ᶠ i in ℱ, Forge.Evidence (X i) := by
  obtain ⟨K,k,v⟩ := Swivel.collect h u
  filter_upwards [h.reverse_samples k.le,v,Forge.uniform.eventual h,h.fine] with i p q m f
  obtain ⟨a,b⟩ := p f (q f)
  exact ⟨_,_,Angular.Sense.block f (X i).valid.input (Reference.triangle_ok _)
    (Realize.Uniform.decoded m) a b⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

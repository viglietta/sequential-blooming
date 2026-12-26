import Blooming.PanelSwivelVisits
import Blooming.PanelSwivelDeparture
namespace Bloom.Plan.MeshCert.Accuracy.Swivel
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
open Target Pattern
open Cert.Ref.Panel (pt U)
open Reference (truth)
open Trace (Flag)
open Finish.Chain
open Angular.Sense.Local (dim)
variable {x : Sample}

open Dock (prefixQ center Aligned Offset)
open Release (twist)
open Scale (nu)
open Set
variable {z : ℚ} {K : ℝ} {r : stages x.input} {i : Fin (dim x)}

open Angular.Sense.Local (viewed UpperSite22 Scan22)
open Cert.Ref.Tangent (Y tip)
open Release (normalB)
open Trend (refAt)
open Realize (tend_dot)
variable {s : ∀ i, Fin (dim (X i)) → Time} {y : α → V}
variable (g : Trend ℱ c X truth)

def Lift (x : Sample) (f : Fine z (allowance z)) :=
  ∀ r : stages x.input, Trace.Compute (Angular.Sense.flags x.input r) →
    ∃ m : Dock.Outgoing x r (x.specimen.index .V) f, m.scan.w 0 = time.start

theorem visits (u : Control x z K) (e : Certified x z (16*K)) (f : Fine z (allowance z))
    (b : Lift x f) : Dock.Visits x f (16*K) := by
  constructor
  · intro r i s t p q _ h
    have m : Dock.Launch x r i := ⟨p,h,q⟩
    obtain ⟨j,y,w⟩ := channel u m
    exact ⟨_,(w.matching u m).same⟩
  · intro r i s t _ p h q _
    exact enter u e f ⟨p,h,q⟩
  · intro r i s t _ p q _ h
    exact over u e f ⟨p,h.elim Or.inr (fun a => Or.inl a.1),q⟩ h
  intro r i s t _ p h
  rcases h with h|h|h
  · exact departure p (j:=.P) h (.inl rfl) u e f
  · exact departure p (j:=.R) h (.inr rfl) u e f
  rw [Dock.trigger h]
  exact b r p

include g
theorem collect (b : ∀ᶠ i in ℱ, ∀ f : Fine (c i) (allowance (c i)), Lift (X i) f) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in ℱ, ∀ f : Fine (c i) (allowance (c i)), Dock.Visits (X i) f K := by
  obtain ⟨k,p,u⟩ := control g
  refine ⟨16*k,by positivity,?_⟩
  filter_upwards [u,certified g (K:=16*k) (by positivity),b] with i t v a f
  exact visits t v f (a f)

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

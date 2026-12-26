import Blooming.PanelTipBudget
import Blooming.PanelTipRates
import Blooming.AngularSmallSenseReady
import Blooming.EmitPlaneFour
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Realize Target
open Cert.Ref.Panel (pt U)
open Cert.Ref (bounds)
open Pattern
namespace Trend
variable (g : Trend ℱ c X v)

open Trace (Flag)
open Angular.Fan (transport_sub transport_smul)

open Angular.Sense.Local
variable {s : ∀ i, Fin (dim (X i)) → Time}

open Reference (truth)
variable (h : Trend ℱ c X truth)
include h

theorem upper_transfer (w : ∀ i, Viewing (X i) (s i))
    (o : ∀ i, (s i (Spatial.Panel.gate (size (X i).input))).val = 1) :
    ∀ᶠ i in ℱ, ∀ f : Fine (c i) (allowance (c i)), Pass.Upper (X i) f (s i) := by
  have u := affine_pair (h.observed w) (refAt c X) truth
  filter_upwards [h.fourth,h.precision_error u.1,h.precision_error u.2,
    h.shift_error o (h.match_rate Forge.kD_ok),h.shift_error o h.coefficient_rate] with i p d q e r f
  refine ⟨(W4 (X i)).2,p f,?_,?_⟩
  · unfold knock at d
    rw [move_g] at d
    exact edge_budget d e
  unfold knock at q
  rw [move_q] at q
  let k := rates f.pos (X i).input
  have b : |(rates f.pos (X i).input).c₀| ≤ 5 := by
    rw [abs_le];constructor <;> linarith only [k.c_lo,k.c_hi]
  exact budget q r b

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

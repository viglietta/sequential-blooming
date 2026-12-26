import Blooming.AngularSmallSenseOrbit
import Blooming.AngularSmallSenseBench
import Blooming.PanelTipTransfer
import Blooming.EmitPlaneSite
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
variable (h : Trend ℱ c X truth)
include h

theorem displaced_tip (w : Placed ℱ c X s) :
    Close ℱ (precision X) (fun i => viewed (X i) (s i) 4)
      (fun i => knock (c i) (X i) (s i)) (pt truth Tangent.tip) := by
  have z := w (Close.same _ (h.tracked s))
  rw [←at_slope h.box, zero_axis, zero_smul,add_zero,predicted_initial h.box] at z
  refine (z.trans (h.stepped s)).change ?_ (fun _ => rfl) rfl
  intro i
  exact ((body (X i)).common (s i) (wall (X i).input) (origin (X i).input) ((X i).ptAt 4))

theorem across_transfer (w : Placed ℱ c X s)
    (o : ∀ i, (s i (Spatial.Panel.gate (size (X i).input))).val = 1) :
    ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Pass.Upper (X i) f (s i) := by
  have u := affine_pair (h.displaced_tip w) (refAt c X) truth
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

theorem indicators (w : Placed ℱ c X s)
    (b : ∀ i, s i ((X i).specimen.index .B) = time.finish)
    (o : ∀ i, guardedAt (X i) (s i) = 1) :
    ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Indicators f (X i) (s i) := by
  filter_upwards [h.across_transfer w o,h.upper_site22 w,h.tilt_error w,
    Local.stable_upper h.box h.past,h.allow.eventually (eventually_ge_atTop 2000000000)]
    with i a u t g large f
  have site := u (b i)
  exact ⟨site,fun small => ⟨_,t f,site.upper f large g small⟩,
    (a f).upper (h.lim i) large (generated_signal (h.pos i) f.limit (h.eq i)) (o i)⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

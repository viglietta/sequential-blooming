import Blooming.AngularSmallSenseEvidence
import Blooming.PanelLow
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

open Dock
open Reference (truth)

def idle (v : Compact.Emit.Fixed) : stages v :=
  Route.set (register v) Route.work (Route.foldedBits (register v))

theorem idle_compute (v : Compact.Emit.Fixed) : Trace.Compute (Angular.Sense.flags v (idle v)) := by
  unfold Angular.Sense.flags Reading.Setting idle Route.set
  rw [view_write]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

structure Stable (f : Angular.Sense.Fine z (allowance z)) (x : Sample) (K : ℝ)
    : Prop extends Bench f x where
  align : ∀ {u}, Monitoring x z K u → Work f x u
  sense : ∀ {u}, Monitoring x z K u → guardedAt x u = 1 → Indicators f x u

namespace Trend
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
variable (h : Trend ℱ c X truth) {K : ℝ} (k : 0 ≤ K)
include h k

theorem monitored :
    ∀ᶠ i in ℱ, ∀ u, Monitoring (X i) (c i) K u →
      ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Work f (X i) u := by
  let β := fun i => {u // Monitoring (X i) (c i) K u}
  let base : ∀ i, β i := fun i => ⟨_,Dock.observed _ _ _ (station_rest (idle_compute _)) k⟩
  have a : ∀ᶠ i in ℱ, ∀ j : β i, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)),
      Work f (X i) j.val := by
    apply Contact.throughout base
    intro s
    exact h.shifted_work (h.displaced k (fun i => (s i).property.nearby))
      (fun i => (s i).property.base)
  exact a.mono fun _ e u w => e ⟨u,w⟩

theorem readout :
    ∀ᶠ i in ℱ, ∀ u, Monitoring (X i) (c i) K u → guardedAt (X i) u = 1 →
      ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Indicators f (X i) u := by
  let β := fun i => {u // Monitoring (X i) (c i) K u ∧ guardedAt (X i) u = 1}
  let base : ∀ i, β i := fun i => ⟨_,
    Dock.observed _ _ _ (station_rest (idle_compute _)) k,guard_rest (idle_compute _)⟩
  have a : ∀ᶠ i in ℱ, ∀ j : β i, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)),
      Indicators f (X i) j.val := by
    apply Contact.throughout base
    intro s
    exact h.indicators (h.displaced k (fun i => (s i).property.1.nearby))
      (fun i => (s i).property.1.top) (fun i => (s i).property.2)
  exact a.mono fun _ e u w g => e ⟨u,w,g⟩

theorem stability :
    ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Stable f (X i) K := by
  filter_upwards [h.monitored k,h.readout k,h.allow.eventually (eventually_ge_atTop 2000000000),
    Local.stable h.box h.past,Local.stable_upper h.box h.past] with i a b l x y f
  exact ⟨⟨l,generated_signal f.pos f.limit (h.eq i),x,y,
    fun {_} s => a _ (Dock.observed _ _ _ s k) f,
    fun {_} s u => b _ (Dock.observed _ _ _ s k) u f⟩,
    fun {_} s => a _ s f,fun {_} s u => b _ s u f⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.AngularSmallSenseDepressed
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

open Dock
variable {K : ℝ}

structure Pressed {z : ℚ} (f : Angular.Sense.Fine z (allowance z))
    (x : Sample) (u : Fin (dim x) → Time) : Prop where
  contact : Angular.Sense.Contact f x.input x.axes (body x) u (A x) (pos x 22)
    ((Angular.Sense.panel z x.input) .px) ((Angular.Sense.panel z x.input) .py)
    (lowCap z x.input + drop (curveA z x) (curveB z x))
  site : LowerSite x u (pos x 22) (gain x.input (body x) u x.axes)

namespace Trend
variable (h : Trend ℱ c X truth) (k : 0 ≤ K)
include h k

theorem pressure {d : α → ℝ} (p : ∀ i, Pitch (X i) (c i) K (s i) (d i)) :
    ∀ᶠ i in ℱ, d i = swing (c i) (X i) →
       ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Pressed f (X i) (s i) := by
  obtain ⟨y,e,w,a⟩ := Dock.setup h k p
  have v := focused a h w (fun i => (p i).base)
  have l := v.hit h sight22 range22 h.side22 (Still.tipSeat truth h.box).2.2
  filter_upwards [l,h.rated,change_level a h w (fun i => (p i).base)] with i u r z t f
  exact ⟨⟨(u f).1,z t r.lower⟩,(u f).2⟩

theorem pressures :
    ∀ᶠ i in ℱ, ∀ u, Pitch (X i) (c i) K u (swing (c i) (X i)) →
       ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Pressed f (X i) u := by
  let β := fun i => {j : (Fin (dim (X i)) → Time) × ℝ // Pitch (X i) (c i) K j.1 j.2}
  let base : ∀ i, β i := fun i => ⟨⟨_,0⟩,pitch_none _ _ k⟩
  have a : ∀ᶠ i in ℱ, ∀ j : β i, j.val.2 = swing (c i) (X i) →
      ∀ f : Angular.Sense.Fine (c i) (allowance (c i)), Pressed f (X i) j.val.1 := by
    apply Contact.throughout base
    intro t
    exact h.pressure k (fun i => (t i).property)
  exact a.mono fun _ e u w => e ⟨⟨u,_⟩,w⟩ rfl

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

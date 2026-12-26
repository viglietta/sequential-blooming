import Blooming.AngularSmallSenseQStep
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

open ReturnQ
open Trace (Compute)
namespace Trend
variable (h : Trend ℱ c X truth)
variable {r : ∀ i, stages (X i).input}
variable (k : ∀ i, Compute (Angular.Sense.flags (X i).input (r i)))

variable {t : α → Time}
open Scale

include h k
theorem retracted [ℱ.NeBot] (z : ∀ i, (t i).val ≤ shift X i) :
    View ℱ X (fun i => sampleStep (X i) (r i) (t i)) := by
  have u := h.first_view k
  exact ⟨fun i => partial_base (k i) (t i),
    h.kicked k z (P:=fun _ => 0) tendsto_const_nhds u.zero,
    h.kicked k z h.axis_nearR.left u.radial,
    h.kicked k z h.axis_nearD.left u.depth,
    h.kicked k z h.wallNormal.left u.normal,
    h.kicked k z h.axis_nearS.left u.height⟩

def Early (x : Sample) (s : stages x.input) (t : Time) (L : ℝ) :=
  ReturnQ.Good x s L t.val ∧
    LowerSite x (sampleStep x s t) (Local.pos x 22) (frame x s).gain

theorem early [ℱ.NeBot] (z : ∀ i, (t i).val ≤ shift X i) :
    ∀ᶠ i in ℱ, Early (X i) (r i) (t i) (allowance (c i)) := by
  have v := h.retracted k z
  have l := v.hit h sight22 range22 h.side22 (Still.tipSeat truth h.box).2.2
  have g := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.shift_zero
    (fun i => (t i).property.1) z
  have p : 0 < -dot (pt truth Tangent.normal) (Panel.relative truth 0) - ((1:ℤ):ℝ) :=
    Cert.Expr.pos Cert.realRoot h.box View.zero_test.2.2
  rw [Int.cast_one] at p
  have u := ((h.gain_q_held k).mul (v.wall0 h)).eventually
    (le_mem_nhds (by rw [neg_one_mul];exact sub_pos.mp p))
  filter_upwards [enough (t:=t) h k g,l,h.fine,u] with i b a f c
  exact ⟨b,⟨(a f).2.near,(a f).2.far,c⟩⟩

omit k in
theorem earliest :
    ∀ᶠ i in ℱ, ∀ r : stages (X i).input, Compute (Angular.Sense.flags (X i).input r) →
      ∀ f : Angular.Sense.Fine (c i) (allowance (c i)),
      Early (X i) r (instant f (X i).input) (allowance (c i)) := by
  by_cases b : ℱ = ⊥
  · simp [b]
  have : ℱ.NeBot := ⟨b⟩
  let β := fun i => {j : stages (X i).input × Time //
    Compute (Angular.Sense.flags (X i).input j.1) ∧ j.2.val ≤ shift X i}
  let base : ∀ i, β i := fun i => ⟨⟨idle _,time.start⟩,idle_compute _,
    (shift_bounds (X i)).1.trans ((shift_bounds _).2.1.trans (shift_bounds _).2.2)⟩
  have a : ∀ᶠ i in ℱ, ∀ j : β i, Early (X i) j.val.1 j.val.2 (allowance (c i)) := by
    apply Contact.throughout base
    intro u
    exact h.early (r:=fun i => (u i).val.1) (t:=fun i => (u i).val.2)
      (fun i => (u i).property.1) (fun i => (u i).property.2)
  filter_upwards [a] with i e r j f
  apply e ⟨⟨r,instant f _⟩,j,?_⟩
  unfold shift
  rw [h.generated_scale]
  exact instant_bound f _

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

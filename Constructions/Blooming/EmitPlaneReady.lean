import Blooming.EmitPlanePositive

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

open Filter Topology
variable {c : ℚ}

theorem positive (pos : 0 < c) (lim : c ≤ limit) (v : Fixed) :
    (output c v).planes.Positive := Static.positive_output pos lim v

def generated (pos : 0 < c) (lim : c ≤ limit) (v : Fixed) : MeshCert.Sample where
  input := v
  seed := output c v
  profile := output_profile pos (lim.trans limit_le) v
  valid := positive pos lim v

theorem Uniform.apply {P : MeshCert.Sample → Prop} (u : Uniform P) :
    ∃ b : ℚ, 0 < b ∧ ∃ k : b ≤ limit, ∀ c, ∀ h : 0 < c, ∀ l : c ≤ b,
      ∀ v, P (generated h (l.trans k) v) := by
  obtain ⟨b,h,l,e⟩ := u
  exact ⟨b,h,l,fun _ p q v => e _ p q (generated p (q.trans l) v) rfl⟩

theorem component (P : MeshCert.Sample → Prop)
    (pass : ∀ (X : ℕ → MeshCert.Sample) (x : Point), x ∈ region →
      MeshCert.Past.Limits atTop X x → ∀ᶠ i in atTop, P (X i)) :
    ∃ b : ℚ, 0 < b ∧ ∃ l : b ≤ limit, ∀ c, ∀ h : 0 < c, ∀ k : c ≤ b,
      ∀ v, P (generated h (k.trans l) v) :=
  (lift_samples _ pass).apply

end
end Bloom.Plan.EmitPlane.Instrument.Forge

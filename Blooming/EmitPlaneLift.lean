import Blooming.EmitPlaneCompact

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

open Filter Topology

structure Trial where
  c : ℚ
  data : MeshCert.Sample
  eq : data.seed = output c data.input

def Uniform (P : MeshCert.Sample → Prop) :=
  ∃ b : ℚ, 0 < b ∧ b ≤ limit ∧ ∀ c, 0 < c → c ≤ b →
    ∀ Y : MeshCert.Sample, Y.seed = output c Y.input → P Y

set_option maxHeartbeats 1000000
theorem lift_samples (P : MeshCert.Sample → Prop)
    (pass : ∀ (X : ℕ → MeshCert.Sample) (x : Point), x ∈ region →
      MeshCert.Past.Limits atTop X x → ∀ᶠ i in atTop, P (X i)) :
    Uniform P := by
  suffices u : ∃ b : ℚ, 0 < b ∧ b ≤ limit ∧
      ∀ i : Trial, 0 < i.c → i.c ≤ b → P i.data by
    obtain ⟨b,h,l,r⟩ := u
    exact ⟨b,h,l,fun c hc lc Y e => r ⟨c,Y,e⟩ hc lc⟩
  apply lift_small Trial.c (fun i => i.data.input) (fun i => P i.data)
  intro e x hx a q h
  let X := fun i => (e i).data
  let c := fun i => (e i).c
  have p : ∀ᶠ i in atTop, 0 < c i ∧ c i ≤ 1/4096 :=
    Eventually.of_forall fun i => ⟨(a i).1,(a i).2.trans limit_le⟩
  have t := step_limit (fun i => (X i).input) (p.mono fun _ y => y.1) q
  exact pass X x hx (limits (X:=X) (c:=c) (s:=fun i => command (c i) (X i).input)
    hx p t h (Eventually.of_forall fun i => (e i).eq))

theorem uniform : Uniform (fun Y => Realize.Uniform Y.specimen) :=
  lift_samples _ fun _ _ hx s => s.uniform hx

end
end Bloom.Plan.EmitPlane.Instrument.Forge

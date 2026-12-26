import Blooming.EmitPlaneForge

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint cast sample triangle)
open Correct (Admissible Settings)
noncomputable section

open Filter Topology
variable {I : Type} {𝓖 : Filter I} {x : Point} {p : I → ℕ} {a : I → RPoint}

theorem probe_limit (hx : x ∈ region)
    (h : ∀ i, Tendsto (fun j => (a j i:ℝ)) 𝓖 (𝓝 (x i)))
    (b : ∀ i, cast (a i) ∈ region) (m : Tendsto (fun i => Scale.dyadic (p i)) 𝓖 (𝓝 0)) :
    Tendsto (fun j => Target.real (rawProbe (p j) (a j))) 𝓖 (𝓝 (Panel.pt x normal)) := by
  have v := fun {f : X} (ok : Reference.Valid f) =>
    Reference.sample_limit (a:=a) ok hx h b m
  exact (v Reference.nx).prodMk_nhds ((v Reference.ny).prodMk_nhds (v Reference.nz))

theorem axial_limit (hx : x ∈ region)
    (h : ∀ i, Tendsto (fun j => (a j i:ℝ)) 𝓖 (𝓝 (x i)))
    (b : ∀ i, cast (a i) ∈ region) (m : Tendsto (fun i => Scale.dyadic (p i)) 𝓖 (𝓝 0)) :
    Tendsto (fun j => (sample Reference.position_ok (p j) (a j):ℝ))
      𝓖 (𝓝 (Spatial.dot (Realize.arm x) (Panel.relative x 6))) :=
  Reference.sample_limit (a:=a) Reference.position_ok hx h b m

set_option maxHeartbeats 1000000
theorem limits {c : I → ℚ} {s : I → Settings} {X : I → MeshCert.Sample}
    (hx : x ∈ region) (pos : ∀ᶠ i in 𝓖, 0 < c i ∧ c i ≤ 1/4096)
    (q : Tendsto (fun i => (step (c i) (X i).input:ℝ)) 𝓖 (𝓝 0))
    (h : ∀ k, Tendsto (fun i => (point (c i) (X i).input (s i) k:ℝ)) 𝓖 (𝓝 (x k)))
    (eq : ∀ᶠ i in 𝓖, (X i).seed = seed (c i) (X i).input (s i)) :
    MeshCert.Past.Limits 𝓖 X x := by
  let y := fun i => point (c i) (X i).input (s i)
  let m := fun i => digits (c i) (X i).input
  have t : Tendsto (fun i => Scale.dyadic (m i)) 𝓖 (𝓝 0) :=
    precision_limit (a:=fun i => (X i).input) (pos.mono fun _ o => o.1) q
  have b : ∀ i, cast (y i) ∈ region := fun i => inside (c i) (X i).input (s i)
  exact Blend.limits (d:=fun i => parameters (m i) (y i)) (ξ:=fun i => y i .y)
    (θ:=fun i => y i .h) (X:=X) (α₀:=c) hx pos q (h .u) (h .y) (h .h)
    (probe_limit (a:=y) hx h b t) (axial_limit (a:=y) hx h b t) eq

end
end Bloom.Plan.EmitPlane.Instrument.Forge

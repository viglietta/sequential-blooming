import Blooming.AngularSmallMixSignals
import Blooming.AngularSmallMixCap

namespace Bloom.Plan.EmitPlane.Instrument.Blend
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {c : ℚ} {v : Fixed} {p : Nat} {y z : ℚ}
open Realize Filter Topology Spatial Target
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {w : Tangent.Point}
    {k : α → Nat} {ξ : α → ℚ} {input : α → Fixed} {α₀ : α → ℚ}

open Cert.Ref.Panel (relative)
variable {d : α → Setup} {θ : α → ℚ} {X : α → MeshCert.Sample}

theorem Signals.limits (o : Signals ℱ d w) (box : Cert.Brackets Cert.Ref.bounds w)
    (pos : ∀ᶠ i in ℱ, 0 < α₀ i ∧ α₀ i ≤ 1/4096)
    (q : Tendsto (fun i => (step (α₀ i) (X i).input:ℝ)) ℱ (𝓝 0))
    (eq : ∀ᶠ i in ℱ, (X i).seed = build (α₀ i) (X i).input (d i)) :
    MeshCert.Past.Limits ℱ X w := by
  have g := sample_limit (d:=d) box (pos.mono fun _ e => e.1) q o.start eq
  obtain ⟨l,r⟩ := caps pos q
  have e := identity box
  refine ⟨q.congr' ?_,g.align (fun i => (X i).profile.window),g.parent,
    ⟨_,_,e.1,e.2,o.left.congr' ?_,o.right.congr' ?_⟩,o.cot.congr' ?_,o.csc.congr' ?_,
    o.probe.congr' ?_,l.congr' ?_,r.congr' ?_,o.axial.congr' ?_⟩
  all_goals
    filter_upwards [eq] with i j
    try unfold MeshCert.Sample.t
    rw [j]
    rfl

theorem limits (box : Cert.Brackets Cert.Ref.bounds w)
    (pos : ∀ᶠ i in ℱ, 0 < α₀ i ∧ α₀ i ≤ 1/4096)
    (q : Tendsto (fun i => (step (α₀ i) (X i).input:ℝ)) ℱ (𝓝 0))
    (s : Tendsto (fun i => ((d i).u:ℝ)) ℱ (𝓝 (w .u)))
    (l : Tendsto (fun i => (ξ i:ℝ)) ℱ (𝓝 (w .y)))
    (m : Tendsto (fun i => (θ i:ℝ)) ℱ (𝓝 (w .h)))
    (a : Tendsto (fun i => real (d i).probe) ℱ (𝓝 (pt w Tangent.normal)))
    (e : Tendsto (fun i => ((d i).axial:ℝ)) ℱ (𝓝 (dot (arm w) (relative w 6))))
    (eq : ∀ᶠ i in ℱ, (X i).seed = build (α₀ i) (X i).input
      (fit (α₀ i) (X i).input (d i) (ξ i) (θ i))) :
    MeshCert.Past.Limits ℱ X w :=
  (signals (d:=d) box pos q s l m a e).limits box pos q eq

end
end Bloom.Plan.EmitPlane.Instrument.Blend

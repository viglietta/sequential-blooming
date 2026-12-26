import Blooming.AngularSmallLimitSetup
import Blooming.CornerBoxSeedResult

namespace Bloom.Plan.EmitPlane.Instrument
open Compact.Emit Angular.Fan Angular.Fan.Round Realize Filter Topology
noncomputable section
variable {α : Type} {ℱ : Filter α} {v : Cert.Ref.Tangent.Point}
    {c : α → ℚ} {d : α → Setup} {h : α → ℚ} {a : α → Fixed}

variable {X : α → MeshCert.Sample}

theorem sample_limit (box : Cert.Brackets Cert.Ref.bounds v)
    (pos : ∀ᶠ i in ℱ, 0 < c i)
    (sc : Tendsto (fun i => (step (c i) (X i).input:ℝ)) ℱ (𝓝 0))
    (u : Tendsto (fun i => ((d i).u:ℝ)) ℱ (𝓝 (v .u)))
    (e : ∀ᶠ i in ℱ, (X i).seed = build (c i) (X i).input (d i)) :
    Approach ℱ (fun i => (X i).seed) v := by
  have a := build_limit (d:=d) box pos sc u
  exact ⟨a.radial.congr' (e.mono fun _ h => by dsimp only;rw [h]),
    a.depth.congr' (e.mono fun _ h => by dsimp only;rw [h]),
    a.height.congr' (e.mono fun _ h => by dsimp only;rw [h]),
    a.parent.congr' (e.mono fun _ h => by dsimp only;rw [h])⟩

theorem built_uniform (box : Cert.Brackets Cert.Ref.bounds v)
    (pos : ∀ᶠ i in ℱ, 0 < c i)
    (sc : Tendsto (fun i => (step (c i) (X i).input:ℝ)) ℱ (𝓝 0))
    (u : Tendsto (fun i => ((d i).u:ℝ)) ℱ (𝓝 (v .u)))
    (l : Tendsto (fun i => ((d i).cot:ℝ)) ℱ (𝓝 (cotan (smallTurn v))))
    (r : Tendsto (fun i => ((d i).csc:ℝ)) ℱ (𝓝 (Realize.csc (smallTurn v))))
    (e : ∀ᶠ i in ℱ, (X i).seed = build (c i) (X i).input (d i))
    (old : Legacy ℱ (fun i => (X i).specimen) v) :
    ∀ᶠ i in ℱ, Realize.Uniform (X i).specimen := by
  have a := sample_limit (d:=d) box pos sc u e
  apply MeshCert.Sample.uniform box (a.align fun i => (X i).profile.window) old
  · apply sc.congr'
    filter_upwards [e] with i j
    rw [MeshCert.Sample.t,j]
    rfl
  · apply l.congr'
    filter_upwards [e] with i j
    rw [j]
    rfl
  apply r.congr'
  filter_upwards [e] with i j
  rw [j]
  rfl

end
end Bloom.Plan.EmitPlane.Instrument

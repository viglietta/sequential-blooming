import Blooming.AngularSmallLimitUniform
namespace Bloom.Plan.EmitPlane.Instrument
open Compact.Emit Angular.Fan Angular.Fan.Round Realize Filter Topology
noncomputable section
variable {α : Type} {ℱ : Filter α} {v : Cert.Ref.Tangent.Point}
    {c : α → ℚ} {d : α → Setup} {h : α → ℚ} {a : α → Fixed}

theorem fill_u (d : Setup) (x : ℚ) : d.u = (fill d x).u := rfl

theorem align_u (c : ℚ) (v : Fixed) (d : Setup) (h : ℚ) :
    d.u = (align c v d h).u := fill_u d (half (build c v d) h)

variable {X : α → MeshCert.Sample}

theorem uniform (box : Cert.Brackets Cert.Ref.bounds v)
    (pos : ∀ᶠ i in ℱ, 0 < c i)
    (sc : Tendsto (fun i => (step (c i) (X i).input:ℝ)) ℱ (𝓝 0))
    (u : Tendsto (fun i => ((d i).u:ℝ)) ℱ (𝓝 (v .u)))
    (angle : Tendsto (fun i => (h i:ℝ)) ℱ (𝓝 (v .h)))
    (e : ∀ᶠ i in ℱ, (X i).seed = build (c i) (X i).input
      (align (c i) (X i).input (d i) (h i)))
    (old : Legacy ℱ (fun i => (X i).specimen) v) :
    ∀ᶠ i in ℱ, Realize.Uniform (X i).specimen := by
  let y i := align (c i) (X i).input (d i) (h i)
  have g := seam_limit (d:=d) (a:=fun i => (X i).input) (h:=h) (c:=c) box pos sc u angle
  have z : Tendsto (fun i => ((y i).u:ℝ)) ℱ (𝓝 (v .u)) :=
    u.congr' (Eventually.of_forall fun i => congrArg (fun q : ℚ => (q:ℝ)) (align_u (c i) (X i).input (d i) (h i)))
  exact built_uniform (X:=X) (c:=c) (d:=y) box pos sc z g.1 g.2 e old

end
end Bloom.Plan.EmitPlane.Instrument

import Blooming.AngularSmallMixAdapt
import Blooming.AngularSmallMixIdentity
import Blooming.AngularSmallLimitAligned
import Blooming.CornerLegacyRows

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

open MeshCert.Past (mix)
open Cert.Ref.Panel (relative)

theorem identity (box : Cert.Brackets Cert.Ref.bounds w) :
    0 < scale (w .y) ∧ mix w (fraction (w .y)) = scale (w .y) • U w .P := by
  have b := band (x:=w) box (t:=w .y) (by norm_num)
  refine ⟨scale_pos b,?_⟩
  rw [Panel.parentC]
  change _ = scale (w .y) • turn (pt w Cert.Ref.F) (w .y) (U w .C)
  rw [←rotation w (w .y) b]
  unfold MeshCert.Past.mix down
  norm_num [real,EmitPlane.Support.base]

structure Signals (ℱ : Filter α) (d : α → Setup) (w : Tangent.Point) : Prop where
  start : Tendsto (fun i => ((d i).u:ℝ)) ℱ (𝓝 (w .u))
  left : Tendsto (fun i => ((d i).pMix:ℝ)) ℱ (𝓝 (fraction (w .y)))
  right : Tendsto (fun i => ((d i).rMix:ℝ)) ℱ (𝓝 (fraction (w .y)))
  cot : Tendsto (fun i => ((d i).cot:ℝ)) ℱ (𝓝 (Realize.cotan (smallTurn w)))
  csc : Tendsto (fun i => ((d i).csc:ℝ)) ℱ (𝓝 (Realize.csc (smallTurn w)))
  probe : Tendsto (fun i => real (d i).probe) ℱ (𝓝 (pt w Tangent.normal))
  axial : Tendsto (fun i => ((d i).axial:ℝ)) ℱ (𝓝 (dot (arm w) (relative w 6)))

variable {d : α → Setup} {θ : α → ℚ}

theorem fill_signals {u l r : α → ℚ}
    (s : Tendsto (fun i => ((d i).u:ℝ)) ℱ (𝓝 (w .u)))
    (z : Tendsto (fun i => (l i:ℝ)) ℱ (𝓝 (fraction (w .y))))
    (k : Tendsto (fun i => (r i:ℝ)) ℱ (𝓝 (fraction (w .y))))
    (m : Tendsto (fun i => (Angular.Fan.Round.cot (u i):ℝ)) ℱ (𝓝 (Realize.cotan (smallTurn w))))
    (b : Tendsto (fun i => (Angular.Fan.Round.csc (u i):ℝ)) ℱ (𝓝 (Realize.csc (smallTurn w))))
    (a : Tendsto (fun i => real (d i).probe) ℱ (𝓝 (pt w Tangent.normal)))
    (e : Tendsto (fun i => ((d i).axial:ℝ)) ℱ (𝓝 (dot (arm w) (relative w 6)))) :
    Signals ℱ (fun i => fill (merge (d i) (l i) (r i)) (u i)) w :=
  ⟨s,z,k,m,b,a,e⟩

theorem signals (box : Cert.Brackets Cert.Ref.bounds w)
    (pos : ∀ᶠ i in ℱ, 0 < α₀ i ∧ α₀ i ≤ 1/4096)
    (q : Tendsto (fun i => (step (α₀ i) (input i):ℝ)) ℱ (𝓝 0))
    (s : Tendsto (fun i => ((d i).u:ℝ)) ℱ (𝓝 (w .u)))
    (l : Tendsto (fun i => (ξ i:ℝ)) ℱ (𝓝 (w .y)))
    (m : Tendsto (fun i => (θ i:ℝ)) ℱ (𝓝 (w .h)))
    (a : Tendsto (fun i => real (d i).probe) ℱ (𝓝 (pt w Tangent.normal)))
    (e : Tendsto (fun i => ((d i).axial:ℝ)) ℱ (𝓝 (dot (arm w) (relative w 6)))) :
    Signals ℱ (fun i => fit (α₀ i) (input i) (d i) (ξ i) (θ i)) w := by
  obtain ⟨f,g⟩ := both box pos q l
  let y i := applyTo (α₀ i) (input i) (d i) (ξ i)
  have u : Tendsto (fun i => ((y i).u:ℝ)) ℱ (𝓝 (w .u)) := by
    have h (d : Setup) (l r : ℚ) : d.u = (merge d l r).u := rfl
    exact s.congr' (Eventually.of_forall fun i =>
      congrArg (fun q : ℚ => (q:ℝ)) (h (d i) (Blend.l (α₀ i) (input i) (ξ i))
        (Blend.r (α₀ i) (input i) (ξ i))))
  have p := build_limit (d:=y) box (pos.mono fun _ h => h.1) q u
  obtain ⟨b,c⟩ := p.cot_limit box m
  exact fill_signals (d:=d) s f g b c a e

end
end Bloom.Plan.EmitPlane.Instrument.Blend

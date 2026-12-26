import Blooming.CornerBoxSeedEnds

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Trace (Flag)
open Filter Topology
open Angular.Fan (Axes)
open Cert.Ref (bounds)
open Cert.Ref.Panel (relative U pt eval)
open Realize (prototype arm i₀ members tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}

open EmitPlane
open Compact.Emit (register)
open Angular.Fan (Profile Window data)
open Scale (kappa)

namespace Sample
open Realize (Strips Uniform Legacy cotan csc smallTurn)

def ofTests {d : Compact.Emit.Fixed} {u : Seed (Logic.N (register d))}
    (g : Profile d u) (split : Probe.splitTest u = true) (tip : Probe.tipTest u = true)
    (signs : test u.planes = true) : Sample :=
  ⟨d,u,g,u.planes.check_iff.mp ((Probe.direct g split tip).mp signs)⟩

theorem split (x : Sample) :
    x.specimen.plane (some .V) =
      dir ((x.seed.cot:ℝ) • x.axes.S - x.axes.D - (x.seed.taper:ℝ) • x.axes.R) := by
  change x.valid.signs.body.plane (number I) = _
  rw [x.valid.signs.plane_eq]
  change dir (real (x.seed.cot • x.seed.S - x.seed.D - x.seed.taper • x.seed.R)) = _
  simp only [Angular.Fan.transport_smul,Angular.Fan.transport_sub]
  rfl

variable {X : α → Sample}

theorem strip : Strips ℱ (fun i => (X i).specimen) (fun i => (X i).t)
    (fun i => (X i).axes.S) := by
  apply Eventually.of_forall
  intro i
  let x := X i
  exact ⟨_,_,x.valid.signs,x.fan,x.axes,x.slope,rfl,
    (x.profile.window.fit x.profile.ordered).strip,x.profile.small,rfl⟩

theorem uniform (box : Cert.Brackets bounds v) (g : Align ℱ (fun i => (X i).axes) v)
    (oldData : Legacy ℱ (fun i => (X i).specimen) v) (l : Tendsto (fun i => (X i).t) ℱ (𝓝 0))
    (cot : Tendsto (fun i => ((X i).seed.cot:ℝ)) ℱ (𝓝 (cotan (smallTurn v))))
    (cosec : Tendsto (fun i => ((X i).seed.csc:ℝ)) ℱ (𝓝 (csc (smallTurn v)))) :
    ∀ᶠ i in ℱ, Realize.Uniform ((X i).specimen) := by
  have taper : Tendsto (fun i => ((X i).seed.taper:ℝ)) ℱ (𝓝 0) := by
    have p := (l.pow 6).mul cosec
    rw [zero_pow (by decide : 6 ≠ 0),zero_mul] at p
    apply p.congr'
    refine Eventually.of_forall fun i => ?_
    simp only [Seed.taper,Seed.η,Seed.κ,t,Rat.cast_mul]; ring
  exact Strips.raw_uniform (strip (X:=X)) box l oldData (ends box g oldData.corners l taper)
    (Eventually.of_forall fun i => (X i).split) g.height g.depth g.radial cot taper

end Sample
end
end Bloom.Plan.MeshCert

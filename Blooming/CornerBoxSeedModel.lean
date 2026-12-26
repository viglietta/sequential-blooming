import Blooming.MeshCertSites
import Blooming.MeshCertLimit
import Blooming.CornerBoxSeedTip
import Blooming.RealizeEmitter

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

structure Sample where
  input : Compact.Emit.Fixed
  seed : Seed (Logic.N (register input))
  profile : Profile input seed
  valid : seed.planes.Positive

namespace Sample

variable (x : Sample)
def t := (x.seed.t:ℝ)
def axes := x.profile.window.axes
def fan := x.profile.ordered.frame
def slope := Angular.Fan.sideRatio x.axes
def specimen := data x.valid.signs

theorem bound : x.fan.mass / kappa x.t ≤ Real.sqrt x.t := by
  let r := register x.input
  let B : ℝ := MachineGraph.scaleBudget r
  have l := x.profile.scale
  have e : 0 < kappa x.t := pow_pos l.pos 3
  have h : x.fan.mass ≤ Scale.sigma (Scale.weightTotal r) x.t :=
    (Mesh.compare x.profile.widths _).trans (Angular.Fan.width_total r x.t).le
  have u : x.fan.mass/kappa x.t ≤ B*x.t :=
    (div_le_div_of_nonneg_right h e.le).trans
      (l.spacing (Scale.ranges r).2.1 (D:=B) le_rfl l.budget.le).1
  have q : B^2*x.t ≤ 1 := l.scale.trans l.unit
  have i : 0 < x.t := l.pos
  refine u.trans ?_
  have g : (B*x.t)^2 ≤ x.t := by
    nlinarith only [mul_le_mul_of_nonneg_right q i.le]
  nlinarith only [Real.sq_sqrt i.le,Real.sqrt_nonneg x.t,g]

theorem corner26 :
    x.specimen.node 26 = lift x.axes ⟨750,0,0⟩ :=
  vertex26 x.valid x.profile.window.sound.det x.profile.localCert x.profile.seam

theorem corner29 :
    x.specimen.node 29 = lift x.axes
      ⟨830,x.fan.foot x.slope,x.fan.height (Logic.N (register x.input)) 830 (x.fan.foot x.slope)⟩ :=
  vertex29 x.valid x.profile.small x.profile.window.sound.det x.profile.localCert

theorem depth : |x.fan.foot x.slope| ≤ 18*x.fan.mass := by
  have e : 0 ≤ x.fan.foot x.slope ∧ x.fan.foot x.slope ≤ 18*x.fan.mass := x.profile.small.near
  rw [abs_of_nonneg e.1]
  exact e.2

theorem height :
    |x.fan.height (Logic.N (register x.input)) 830 (x.fan.foot x.slope)| ≤ 9*x.fan.mass := by
  obtain ⟨l,h⟩ := x.profile.small.near
  exact x.fan.bound (by norm_num) (by norm_num) le_rfl (by exact le_trans (by norm_num) l)
    (show x.profile.ordered.frame.foot (Angular.Fan.sideRatio x.profile.window.axes) ≤ 8 by
      linarith only [h,x.profile.small.budget,x.profile.small.one])

end Sample

end
end Bloom.Plan.MeshCert

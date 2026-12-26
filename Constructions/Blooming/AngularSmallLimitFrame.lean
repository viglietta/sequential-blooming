import Blooming.AngularSmallRoundSeam
import Blooming.MeshCertLimit
import Blooming.RealizeEmitter

namespace Bloom.Angular.Fan.Round
open Plan Plan.EmitPlane Target Spatial Realize Filter Topology
open Cert.Ref
open Cert.Ref.Panel (U pt)
noncomputable section
variable {n : Nat} {b : Seed n} {α : Type} {ℱ : Filter α}
    {v : Tangent.Point} {k : α → Nat} {y : ∀ i, Seed (k i)} {p : α → Nat}

theorem length_limit {a : α → V}
    (prec : Tendsto (fun i => Scale.dyadic (p i)) ℱ (𝓝 0))
    (size : ∀ᶠ i in ℱ, Normalized (a i) (p i)) :
    Tendsto (fun i => mag (a i)) ℱ (𝓝 1) := by
  have low : Tendsto (fun i => 1 - (10:ℝ)^9 * Scale.dyadic (p i)) ℱ (𝓝 1) := by
    simpa using (prec.const_mul ((10:ℝ)^9)).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    (size.mono (fun _ h => h.1.le)) (size.mono (fun _ h => h.2))

theorem directional {a r : α → V} {x : V}
    (l : Tendsto (fun i => mag (a i)) ℱ (𝓝 1))
    (d : Tendsto r ℱ (𝓝 x)) (nz : 0 < Spatial.sq x)
    (ok : ∀ᶠ i in ℱ, ∃ z : ℝ, 0 < z ∧ a i = z • r i) :
    Tendsto a ℱ (𝓝 (dir x)) := by
  have h := l.smul (tend_dir d (by intro e; simp [e,Spatial.sq,dot] at nz))
  rw [one_smul] at h
  apply h.congr'
  filter_upwards [ok,l.eventually (lt_mem_nhds zero_lt_one)] with i e z
  obtain ⟨s,g,m⟩ := e
  have good : 0 < Spatial.sq (a i) := by
    rw [← mag_sq];exact pow_pos z 2
  have a₀ := reconstruct good
  rw [m,dir_scale g] at a₀
  rw [m]
  exact a₀

def baseVec (u : ℝ) : V :=
  cross (real EmitPlane.Support.fixedE) (36+360*u,0,-270+4500*u)
def front (b : Seed n) := real (b.cScale • EmitPlane.Support.fixedC.1)

theorem base_eq (b : Seed n) : real b.S₀ = baseVec b.u := by
  ext <;> simp [baseVec,Seed.S₀,real,Planes.wedge,cross]

theorem frame_eq (v : Tangent.Point) :
    pt v Tangent.E0 = real EmitPlane.Support.fixedE ∧
    baseVec (v .u) = cross (pt v Tangent.E0) (pt v Tangent.D4) ∧
    cross (pt v Cert.Ref.d0) (pt v Tangent.E0) = wall := by
  refine ⟨?_,?_,?_⟩ <;> ext <;>
    norm_num [baseVec,wall,real,EmitPlane.Support.fixedE,EmitPlane.Support.fixedC,
      pt,vec,Tangent.E0,Tangent.D4,Cert.Ref.d0,Cert.Ref.u,Cert.Expr.point,
      Cert.Expr.eval,cross]

theorem start (v : Tangent.Point) :
    arm v = dir (real EmitPlane.Support.fixedE) ∧
    U v .c = dir (baseVec (v .u)) ∧ U v .C = dir wall := by
  refine ⟨?_,?_,?_⟩
  · rw [arm,Tangent.edge,Panel.unit_pt,(frame_eq v).1]
  · change pt v (Cert.Ref.unit Cert.Ref.c.N) = _
    rw [Panel.unit_pt,Panel.rawc,(frame_eq v).2.1]
  · change pt v (Cert.Ref.unit Cert.Ref.C.N) = _
    rw [Panel.unit_pt,Panel.rawC,(frame_eq v).2.2,dir_scale (by norm_num)]

theorem unit (v : Tangent.Point) (box : Cert.Brackets Cert.Ref.bounds v) :
    0 < Spatial.sq (real EmitPlane.Support.fixedE) ∧
    0 < Spatial.sq (baseVec (v .u)) ∧ 0 < Spatial.sq wall := by
  have pos {x : V} (k : Spatial.sq (dir x) = 1) : 0 < Spatial.sq x := by
    rw [dir,square_scale] at k
    exact (nonneg x).lt_of_ne (fun m => by rw [←m,mul_zero] at k; norm_num at k)
  refine ⟨?_,pos ?_,pos ?_⟩
  · rw [← (frame_eq v).1]
    exact Panel.positiveE v
  · rw [← (start v).2.1]
    exact child_one box
  rw [← (start v).2.2]
  exact Panel.unitC v

end
end Bloom.Angular.Fan.Round

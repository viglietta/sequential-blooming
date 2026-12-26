import Blooming.AngularSmallSeedRows
import Blooming.MeshCertChart

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan Plan.EmitPlane Target
noncomputable section
variable {n : Nat} {b : Seed n} {f : Mesh.Frame n} {a : Axes} {δ : ℝ}

open MeshCert (chart det lift)

theorem Sound.det (d : Sound a) : MeshCert.det a ≠ 0 := by
  have e : 1/2 ≤ |MeshCert.det a| := d.volume
  exact abs_pos.mp (by linarith only [e])

theorem Sound.chart_eq (d : Sound a) {x y : V} (e : chart a x = chart a y) : x = y := by
  have eq (x : V) : lift a (chart a x) = x := by
    have z : (dot a.R x • cross a.D a.S + dot a.D x • cross a.S a.R +
        dot a.S x • cross a.R a.D) = (MeshCert.det a) • x := by
      ext <;> simp [dot,cross,MeshCert.det] <;> ring
    simp only [lift,chart,z,smul_smul,inv_mul_cancel₀ d.det,one_smul]
  exact (eq x).symm.trans ((congrArg (lift a) e).trans (eq y))

def wall := Target.real EmitPlane.Support.fixedC.1

def component (x : V) := -(dot x wall) / Spatial.sq x
def sideRatio (a : Axes) := component a.S / component a.D

theorem Fit.perp (e : Fit b a f) :
    dot a.R a.D = 0 ∧ dot a.R a.S = 0 ∧ dot a.D a.S = 0 ∧ dot a.R wall = 0 := by
  rw [←e.radial,←e.depth,←e.base]
  have w (x y : PointQ) : real (Planes.wedge x y) = cross (real x) (real y) := by
    ext <;> simp [real,Planes.wedge,cross]
  simp only [Seed.R,Seed.D,Seed.S,transport_smul,w,dot_left,dot_right]
  have z (x y : V) : dot y (cross x y) = 0 ∧ dot (cross x y) x = 0 := by
    constructor <;> simp [cross,dot] <;> ring
  have p : dot (real EmitPlane.Support.fixedE) wall = 0 := by
    norm_num [EmitPlane.Support.fixedE,wall,EmitPlane.Support.fixedC,real,dot]
  simp only [Seed.S₀,w,(z _ _).1,(z _ _).2,p,dot_perp,mul_zero,and_self]

theorem Fit.side (e : Fit b a f) (d : Sound a) (p : 0 < component a.D) :
    Fan.Support b.planes.raw (label .C) ((-1:ℝ) • a.D - sideRatio a • a.S) 0 := by
  have fit (x : V) : -component x * Spatial.sq x = dot x wall := by
    by_cases w : Spatial.sq x = 0
    · rw [sq_zero w]
      simp [dot,Spatial.sq]
    unfold component
    field_simp
  refine ⟨component a.D,p,?_,?_⟩
  · change wall = _
    apply d.chart_eq
    obtain ⟨rd,rs,ds,rc⟩ := e.perp
    have sd : dot a.S a.D = 0 := by rw [dot_swap,ds]
    have ratio : component a.D * sideRatio a = component a.S := by
      rw [sideRatio,mul_div_cancel₀ _ p.ne']
    simp only [chart,dot_right,dot_minus,rd,rs,ds,sd,rc]
    have y := fit a.D
    have z := fit a.S
    unfold Spatial.sq at y z
    congr 1
    · ring
    · linarith only [y]
    · linarith only [z,congrArg (· * dot a.S a.S) ratio]
  · rw [mul_zero]
    change ((0:ℚ):ℝ) = 0
    simp

end
end Bloom.Angular.Fan

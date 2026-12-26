import Blooming.AngularSmallSeedOrtho
import Blooming.MeshCertStatic

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern EmitPlane
open Angular.Fan (Window Profile)
open Mesh.Frame (Point)
variable {n : Nat} {b : Seed n}

namespace Probe

def R := real EmitPlane.Support.fixedE
def S (u : ℝ) := cross R (36+360*u,0,-270+4500*u)
def D (u : ℝ) := cross (S u) R

def span (u x y z : ℝ) := x • R + y • D u + z • S u

theorem span_eq (w : Window b) (p : Point) :
    lift w.axes p = span b.u
      (p.r / Spatial.sq w.axes.R * b.rScale)
      (p.d / Spatial.sq w.axes.D * b.dScale)
      (p.h / Spatial.sq w.axes.S * b.sScale) := by
  have g : 0 < Spatial.sq w.axes.S := by
    change 0 < Spatial.sq (real b.S)
    linarith only [w.lengths.2.2]
  have m : lift w.axes p =
      (p.r/Spatial.sq w.axes.R) • w.axes.R +
      (p.d/Spatial.sq w.axes.D) • w.axes.D +
      (p.h/Spatial.sq w.axes.S) • w.axes.S := by
    apply w.sound.chart_eq
    rw [fromChart _ w.sound.det]
    have qr := w.ortho.1
    have qs := w.ortho.2.1
    have qd := w.ortho.2.2
    have t : dot w.axes.D w.axes.R = 0 := (dot_swap ..).trans qr
    have z : dot w.axes.S w.axes.R = 0 := (dot_swap ..).trans qs
    have h : dot w.axes.S w.axes.D = 0 := (dot_swap ..).trans qd
    have e (v : V) : dot v v = Spatial.sq v := rfl
    simp only [chart,dot_plus,dot_right,qr,qs,qd,t,z,h,e,mul_zero,add_zero,zero_add,
      div_mul_cancel₀ _ g.ne',div_mul_cancel₀ _ w.rpos.ne',div_mul_cancel₀ _ w.dpos.ne']
  have r : w.axes.R = (b.rScale:ℝ) • R := by
    ext <;> simp [Window.axes,Seed.R,real,R]
  have d : w.axes.D = (b.dScale:ℝ) • D b.u := by
    ext <;> simp [Window.axes,Seed.D,Seed.S₀,Planes.wedge,real,R,D,S,cross]
  have s : w.axes.S = (b.sScale:ℝ) • S b.u := by
    ext <;> simp [Window.axes,Seed.S,Seed.S₀,Planes.wedge,real,R,S,cross]
  rw [m,r,d,s,span,smul_smul,smul_smul,smul_smul]

end Probe
end
end Bloom.Plan.MeshCert

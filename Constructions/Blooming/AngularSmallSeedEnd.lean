import Blooming.AngularSmallSeedChart
import Blooming.MeshCert
import Blooming.EmitPlaneAngle

namespace Bloom.Angular.Fan.Profile
open Spatial Realize Pattern Plan Plan.EmitPlane Compact Compact.Emit
noncomputable section
variable {v : Fixed} {b : Seed (Logic.N (register v))}

theorem positive (g : Profile v b)
    (outside : MeshCert.Fresh g.window.axes b.planes) (kept : MeshCert.Fixed b.planes) :
    b.planes.Positive :=
  MeshCert.positive (by unfold Logic.N; omega) g.small g.window.sound.det
    g.localCert g.seam outside kept

def physical (g : Profile v b) (s : b.planes.Positive)
    (fw : Route.Forward (register v) s.body.motion.Strict)
    (rates : Reading.Rates) (height : Route.Sites (register v) → ℝ)
    (block : Reading.Evidence (register v) rates s.body.motion.Weak height)
    (branch : Plan.Measured (register v) (stop v.b) (spare v.m v.G.length)
      (finalBits v.G v.a v.b) rates s.body (Angular.timeAt v s.table)) :
    Physical v b.planes :=
  ⟨s,fw,rates,height,block,g.selector s,branch⟩

theorem real_angle (g : Profile v b) (s : b.planes.Positive) :
    ∀ z : Spatial.Time, (timeAt v s.table).val ≤ z.val →
    Plan.Good (register v) (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b)
      .ordinary z.val ∧
    (z.val = (timeAt v s.table).val →
    Plan.Good (register v) (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b)
      .entry z.val) :=
  Angular.calibrated v s.signs (g.selector s)

end
end Bloom.Angular.Fan.Profile

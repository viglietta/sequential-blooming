import Blooming.EmitPlaneReady

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Spatial Search Target Bridge Compact Compact.Emit Angular
open ConvexUnfolding.SectionE.RegisteredPairMaps
noncomputable section

def Paused (x : MeshCert.Sample) :=
  let v := x.input
  Plan.Six (register v) (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b)
    x.valid.body (timeAt v x.valid.table)

structure Witness (x : MeshCert.Sample) where
  forward : Route.Forward (register x.input) x.valid.body.motion.Strict
  rates : Reading.Rates
  height : Route.Sites (register x.input) → ℝ
  block : Reading.Evidence (register x.input) rates x.valid.body.motion.Weak height
  six : Paused x

namespace Witness
variable {x : MeshCert.Sample} (s : Witness x)

include s in
theorem runs :
    Plan.Runs x.valid.body (selector x.input.G x.input.a x.input.b) (timeAt x.input x.valid.table)
      (time.rest (folded _)) (time.rest (flat _)) (instructions x.input.G x.input.a x.input.b) := by
  exact Plan.certificate _ _ _ _ s.forward (ready x.input)
    (AngleFraction.exact_angle x.valid.table.input (rules x.input).bounds (ready x.input)).1 s.six

def drawing : Drawing (Plan.H x.input) :=
  ⟨x.valid.body,x.seed.planes.raw.packet,x.valid.table.shape.points,x.valid.table.shape.exactList,x.valid.correct,
    x.valid.table.input,s.runs.paused.net⟩

def supplied : Angular.Supplied (Plan.H x.input) where
  drawing := s.drawing
  index := selector x.input.G x.input.a x.input.b
  stop := Compact.fraction x.input.G x.input.a x.input.b
  whenPaused := timeAt x.input x.valid.table
  interior := (AngleFraction.exact_angle x.valid.table.input (rules x.input).bounds (ready x.input)).1
  proper := by
    have a := fraction_ok x.input.G x.input.a x.input.b x.input.ha x.input.hb
    exact_mod_cast a
  angle := (AngleFraction.exact_angle x.valid.table.input (rules x.input).bounds (ready x.input)).2.2.2
  sequence := instructions x.input.G x.input.a x.input.b
  valid := s.runs

theorem optimal : s.supplied.optimal :=
  (shortest _ _ _ x.input.ha x.input.hb x.valid.body s.rates s.height s.block s.supplied.interior
    s.runs.paused).2.2

def realizes : Transfer (register x.input) s.drawing :=
  ⟨Route.deployment _ s.forward,Reading.barriers (rules x.input).bounds s.block⟩

theorem answer (mode : Mode) :
    SingleCut.Reach (reversal x.input.G) x.input.a x.input.b ↔ Wins s.supplied.drawing mode :=
  (reach_iff x.input.G x.input.a x.input.b x.input.ha x.input.hb).trans (Target.answer s.realizes (rules x.input) mode)

theorem word :
    s.supplied.word = Complexity.pairWords (emitted x.seed.planes) (Plan.command x.input) := rfl

end Witness

end
end Bloom.Plan.EmitPlane.Instrument.Forge

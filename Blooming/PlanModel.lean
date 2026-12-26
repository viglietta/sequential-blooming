import Blooming.PlanCompact
import Blooming.PlanShape

namespace Bloom.Compact
open Spatial Target Search
open SingleCut.Marked (valid)
noncomputable section
variable {m : Nat} (G : Net m) (a b : Logic.Word m)

structure Model (ha : valid G a) (hb : valid G b) where
  body : Solid (hinges G a b)
  shape : Plan.Shape (n:=Logic.N (test G a b)) body
  data : Packet (hinges G a b)
  exactData : Represents data body
  input : body.Input
  free : Route.Forward (test G a b) body.motion.Strict
  fractional : Plan.Six (test G a b) (stop b) (spare m G.length) (finalBits G a b)
    body (instant G a b ha hb)
  rates : Reading.Rates
  height : Route.Sites (test G a b) → ℝ
  block : Reading.Evidence (test G a b) rates body.motion.Weak height

variable {G a b} {ha : valid G a} {hb : valid G b}
namespace Model
variable (s : Model G a b ha hb)

theorem runs : Plan.Runs s.body (selector G a b) (instant G a b ha hb)
    (time.rest (folded _)) (time.rest (flat _)) (instructions G a b) :=
  Plan.certificate _ _ _ _ s.free (final_prepared G a b ha hb)
    (fraction_ok G a b ha hb) s.fractional

def drawing : Drawing (hinges G a b) :=
  ⟨s.body,s.data,s.shape.points,s.shape.exactList,s.exactData,s.input,s.runs.paused.net⟩

def supplied : Plan.Supplied (hinges G a b) :=
  ⟨s.drawing,selector G a b,fraction G a b,instant G a b ha hb,rfl,
    fraction_ok G a b ha hb,instructions G a b,s.runs⟩

theorem optimal : s.supplied.optimal :=
  (shortest G a b ha hb s.body s.rates s.height s.block (fraction_ok G a b ha hb)
    s.runs.paused).2.2

def realizes : Transfer (test G a b) s.drawing :=
  ⟨Route.deployment _ s.free,Reading.barriers (graph G a b ha hb).bounds s.block⟩

theorem answer (mode : Mode) :
    SingleCut.Reach (reversal G) a b ↔ Wins s.supplied.drawing mode :=
  (reach_iff G a b ha hb).trans (Target.answer s.realizes (graph G a b ha hb) mode)

theorem counts : s.supplied.sequence.length = 10*m + 4*G.length + 33 ∧
    s.drawing.vertices.length = 20*m + 8*G.length + 62 := by
  refine ⟨s.supplied.size.trans (face_count G a b),?_⟩
  change s.shape.points.length = _
  rw [s.shape.cardinality.1,data_count]
  omega

end Model
end
end Bloom.Compact

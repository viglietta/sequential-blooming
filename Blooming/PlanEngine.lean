import Blooming.PlanFinal
import Blooming.PlanProbe
import Blooming.CompactFixed

namespace Bloom.Plan
open Compact Compact.Emit Bridge Spatial Search
noncomputable section

structure Engine (v : Fixed) where
  body : Solid (hinges v.G v.a v.b)
  shape : Shape (n:=Logic.N (register v)) body
  packet : Packet (hinges v.G v.a v.b)
  exactData : Represents packet body
  input : body.Input
  forward : Route.Forward (register v) body.motion.Strict
  rates : Reading.Rates
  height : Route.Sites (register v) → ℝ
  block : Reading.Evidence (register v) rates body.motion.Weak height
  branch : Measured (register v) (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b)
    rates body (instant v.G v.a v.b v.ha v.hb)

variable {v : Fixed}
def Engine.model (a : Engine v) : Model v.G v.a v.b v.ha v.hb :=
  ⟨a.body,a.shape,a.packet,a.exactData,a.input,a.forward,
    measured (graph v.G v.a v.b v.ha v.hb) a.branch
      (final_prepared v.G v.a v.b v.ha v.hb) rfl a.shape.fixed a.forward,
    a.rates,a.height,a.block⟩

def Engine.word (a : Engine v) := a.model.supplied.word

def Uniform :=
  ∃ g : Complexity.Word → Complexity.Word, Complexity.PolyTime g ∧
    ∀ v : Fixed, ∃ a : Engine v, a.word = g (encode v)

theorem geometry_of_uniform (h : Uniform) : Geometry := by
  obtain ⟨g,t,r⟩ := h
  obtain ⟨f,tf,w⟩ := transducer
  refine ⟨_,t.comp tf,fun i => ?_⟩
  obtain ⟨a,e⟩ := r (fixed i)
  exact ⟨a.model,e.trans (congrArg g (w i).symm)⟩

theorem supplied_hard (h : Uniform) (mode : Mode) : Hard mode :=
  hardness (geometry_of_uniform h) mode

theorem complete (h : Uniform) (real : TapeSpace.InPSPACE Search.Binary.Language) :
    Goal ∧ Target.Goal := conditional (geometry_of_uniform h) real

end
end Bloom.Plan

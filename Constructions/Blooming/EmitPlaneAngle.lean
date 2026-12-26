import Blooming.EmitPlane

namespace Bloom.Plan.EmitPlane
open Compact Compact.Emit Bridge Search Spatial Search.Binary.Gen
noncomputable section

abbrev layout (v : Fixed) := Planes (Logic.N (register v))

structure Physical (v : Fixed) (p : layout v) where
  positive : p.Positive
  forward : Route.Forward (register v) positive.body.motion.Strict
  rates : Reading.Rates
  height : Route.Sites (register v) → ℝ
  block : Reading.Evidence (register v) rates positive.body.motion.Weak height
  small : (Spare.weight (register v) (spare v.m v.G.length) : ℝ) *
    (AngleFraction.selectorTangent (register v) positive.body)^2 ≤ 1/4
  branch : Plan.Measured (register v) (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b)
    rates positive.body (Angular.timeAt v positive.table)

variable {v : Fixed} {p : layout v}

def Physical.construct (h : Physical v p) : Angular.Construction v :=
  ⟨h.positive.body,h.positive.table,p.raw.packet,h.positive.correct,
    h.forward,h.rates,h.height,h.block,h.small,h.branch⟩

theorem Physical.word (h : Physical v p) :
    h.construct.supplied.word = Complexity.pairWords (emitted p) (Plan.command v) := rfl

def source (i : NCLWord.Input) := Compact.Emit.output (fixed i)

def PlanesOnly :=
  ∃ planes : ∀ i : NCLWord.Input, layout (fixed i),
    Fast source (fun i => tape (planes i)) ∧
      ∀ i, Nonempty (Physical (fixed i) (planes i))

theorem numerical (commands : Fast source (fun i => Plan.command (fixed i)))
    (h : PlanesOnly) : Angular.Numerical := by
  obtain ⟨planes,a,b⟩ := h
  obtain ⟨g,t,e⟩ := (Source.emit (r:=planes) a).pair commands
  refine ⟨g,t,fun i => ?_⟩
  obtain ⟨m⟩ := b i
  exact ⟨m.construct,m.word.trans (e i).symm⟩

end
end Bloom.Plan.EmitPlane

import Blooming.EmitPlaneCommand
import Blooming.LocalSpace

namespace Bloom.Plan.EmitPlane
open Compact Compact.Emit Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
noncomputable section

open Search (Mode)
open Target (Wins)

def MarkedPlanes :=
  ∃ planes : ∀ i : NCLWord.Input, layout (fixed i),
    Fast original (fun i => tape (planes i)) ∧
      ∀ i, Nonempty (Physical (fixed i) (planes i))

theorem PlanesOnly.marked : PlanesOnly → MarkedPlanes := by
  rintro ⟨p,g,h⟩
  exact ⟨p,g.via id from_marked,h⟩

theorem program (h : MarkedPlanes) : ∃ g : Word → Word, PolyTime g ∧
    ∀ i : NCLWord.Input, ∃ a : Angular.Construction (fixed i), a.supplied.word = g (original i) := by
  obtain ⟨planes,a,b⟩ := h
  obtain ⟨g,t,e⟩ := (Source.emit (r:=planes) a).pair command_original
  refine ⟨g,t,fun i => ?_⟩
  obtain ⟨m⟩ := b i
  exact ⟨m.construct,m.word.trans (e i).symm⟩

theorem reduction (geo : MarkedPlanes) (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧
      ∀ w, ∃ n, ∃ d : Angular.Supplied (n+16), d.word = f w ∧ d.optimal ∧
        Nonempty (Plan.Shape (n:=n) d.drawing.solid) ∧
        d.sequence.length = n+17 ∧ ∀ mode, A w ↔ Wins d.drawing mode := by
  obtain ⟨g,fast,build⟩ := program geo
  obtain ⟨i,time,reach⟩ := Latch.fixed_source A h
  refine ⟨_,fast.comp time,fun w => ?_⟩
  obtain ⟨a,e⟩ := build (i w)
  exact ⟨_,a.supplied,e,a.optimal,⟨a.table.shape⟩,
    (Plan.instructions_size _).2.1,fun mode => (reach w).trans (a.answer mode)⟩

theorem hard (geo : MarkedPlanes) (mode : Mode) : Angular.Hard mode := by
  intro L h
  obtain ⟨f,t,r⟩ := reduction geo L h
  refine ⟨_,t,fun w => ?_⟩
  obtain ⟨_,d,e,o,_,_,a⟩ := r w
  exact ⟨_,d,e,o,a mode⟩

theorem bare (geo : MarkedPlanes) (mode : Mode) : Target.Hard mode := by
  intro A h
  obtain ⟨f,t,r⟩ := reduction geo A h
  refine ⟨_,firstWord_polyTime.comp t,fun w => ?_⟩
  obtain ⟨n,d,e,_,_,_,a⟩ := r w
  refine ⟨_,d.drawing,?_,a mode⟩
  simpa only [Angular.Supplied.word,firstWord_pair,Function.comp_apply] using
    congrArg firstWord e

theorem complete (geo : MarkedPlanes) : Angular.Goal ∧ Target.Goal :=
  ⟨fun m => ⟨Search.Binary.Turn.memberAngle m,hard geo m⟩,
   fun m => ⟨Search.Binary.Turn.member m,bare geo m⟩⟩

theorem PlanesOnly.complete (geo : PlanesOnly) : Angular.Goal ∧ Target.Goal :=
  EmitPlane.complete geo.marked

end
end Bloom.Plan.EmitPlane

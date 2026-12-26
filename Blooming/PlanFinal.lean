import Blooming.Compact
import Blooming.PlanModel

namespace Bloom.Plan
open Compact Compact.Latch Bridge
open ConvexUnfolding.SectionE.RegisteredPairMaps

abbrev Family (i : NCLWord.Input) :=
  Model (net i.2) (entry i.2) (exit i.2) (entry_ok i.2) (exit_ok i.2)

def Geometry : Prop :=
  ∃ g : Complexity.Word → Complexity.Word, Complexity.PolyTime g ∧
    ∀ i : NCLWord.Input, ∃ a : Family i, a.supplied.word = g (NCLWord.encode i.2)

theorem reduction (geo : Geometry) (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ w, ∃ n, ∃ d : Supplied (n+16), d.word = f w ∧ d.optimal ∧
        Nonempty (Shape (n:=n) d.drawing.solid) ∧
        ∀ mode, A w ↔ Target.Wins d.drawing mode := by
  obtain ⟨g,fast,build⟩ := geo
  obtain ⟨i,time,reach⟩ := fixed_source A h
  refine ⟨_,fast.comp time,fun w => ?_⟩
  obtain ⟨a,code⟩ := build (i w)
  exact ⟨_,a.supplied,code,a.optimal,⟨a.shape⟩,fun mode => (reach w).trans (a.answer mode)⟩

theorem hardness (geo : Geometry) (mode : Search.Mode) : Hard mode := by
  intro A h
  obtain ⟨f,t,r⟩ := reduction geo A h
  refine ⟨f,t,fun w => ?_⟩
  obtain ⟨n,d,e,ok,_,a⟩ := r w
  exact ⟨_,d,e,ok,a mode⟩

theorem bare (geo : Geometry) (mode : Search.Mode) : Target.Hard mode := by
  intro A h
  obtain ⟨f,t,r⟩ := reduction geo A h
  refine ⟨_,firstWord_polyTime.comp t,fun w => ?_⟩
  obtain ⟨n,d,e,_,_,a⟩ := r w
  refine ⟨_,d.drawing,?_,a mode⟩
  simpa only [Supplied.word, firstWord_pair, Function.comp_apply] using congrArg firstWord e

theorem conditional (geo : Geometry)
    (real : TapeSpace.InPSPACE Search.Binary.Language) : Goal ∧ Target.Goal := by
  have u := Search.Binary.upper_of_single real
  exact ⟨fun mode => ⟨member (u mode),hardness geo mode⟩,
    fun mode => ⟨u mode,bare geo mode⟩⟩

end Bloom.Plan

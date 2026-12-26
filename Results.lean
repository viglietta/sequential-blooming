import OnceTotal
import BloomTotal

namespace Bloom.Results
open Complexity Bridge.TapeSpace Spatial Spatial.Solid Dilate
open Search (Mode)
open ConvexUnfolding.SectionE.RegisteredPairMaps
noncomputable section

theorem theorem_one :
    ∃ b : Angular.Supplied 70,
      integerVertices b.drawing ∧ b.drawing.solid.Net ∧
      faceCount b.drawing.solid = 71 ∧ b.drawing.vertices.length = 138 ∧ b.sequence.length = 71 ∧
      b.drawing.solid.Paused b.index b.whenPaused
        (time.rest (folded 70)) (time.rest (flat 70)) 71 ∧
      oneInterruptionIsOptimal b.drawing.solid ∧
      (∀ mode, ¬Target.Wins b.drawing mode) ∧
      ∀ l k, sequential b.drawing.solid l k → 1 ≤ k :=
  example_71

theorem theorem_two (mode : Mode) :
    ∀ A : Language, InNP A →
      PolyRed A (integerOnceLanguage mode) ∧ PolyRed A (onceLanguage mode) :=
  fun A h => ⟨integer_once_hard mode A h,once_hard mode A h⟩

theorem theorem_three (mode : Mode) :
    Target.CompleteLanguage (Target.integerLanguage mode) ∧
    Target.CompleteLanguage (Target.language mode) :=
  ⟨Target.integerLanguage_complete mode,Target.language_complete mode⟩

theorem input_checks :
    InPSPACE Target.integerWord ∧ InPSPACE Target.validWord :=
  ⟨Target.integerWord_space,Target.validWord_space⟩

theorem reject_invalid (mode : Mode) (w : Word) :
    (¬Target.validWord w →
      ¬Target.language mode w ∧ ¬onceLanguage mode w) ∧
    (¬Target.integerWord w →
      ¬Target.integerLanguage mode w ∧ ¬integerOnceLanguage mode w) := by
  constructor
  · intro bad
    constructor
    · rintro ⟨n,d,e,_⟩
      exact bad ⟨n,d,e⟩
    rintro ⟨n,d,e,_⟩
    exact bad ⟨n,d,e⟩
  intro bad
  constructor
  · rintro ⟨n,d,i,e,_⟩
    exact bad ⟨n,d,i,e⟩
  rintro ⟨n,d,e,i,_⟩
  exact bad ⟨n,d,i,e⟩

theorem shortest_blooming_output (A : Language) (space : InPSPACE A) :
    ∃ f g : Word → Word, PolyTime f ∧ PolyTime g ∧
      ∀ w, ∃ n, ∃ b : Angular.Supplied n,
        b.drawing.word = f w ∧ Plan.label b.index b.stop b.sequence = g w ∧
        integerVertices b.drawing ∧ b.drawing.solid.Net ∧
        b.optimal ∧ b.sequence.length = n+1 ∧
        b.drawing.solid.Paused b.index b.whenPaused
          (time.rest (folded n)) (time.rest (flat n)) (n+1) ∧
        oneInterruptionIsOptimal b.drawing.solid ∧ atLeastThreeTurns b.drawing.solid b.index ∧
        ∀ mode, (A w ↔ Target.integerLanguage mode (f w)) ∧
          (A w ↔ Target.language mode (f w)) := by
  obtain ⟨u,t,r⟩ := common_reduction A space
  refine ⟨_,_,firstWord_polyTime.comp t,secondWord_polyTime.comp t,fun w => ?_⟩
  obtain ⟨n,b,e,i,net,o,len,pause,opt,turns,k⟩ := r w
  refine ⟨n,b,?_,?_,i,net,o,len,pause,opt,turns,fun mode => ?_⟩
  · rw [Function.comp_apply,← e,Angular.Supplied.word,firstWord_pair]
  · rw [Function.comp_apply,← e,Angular.Supplied.word,secondWord_pair]
  rw [Function.comp_apply,← e,Angular.Supplied.word,firstWord_pair,
    Target.integerLanguage_iff mode b.drawing i,Target.language_iff]
  exact ⟨k mode,k mode⟩

end
end Bloom.Results

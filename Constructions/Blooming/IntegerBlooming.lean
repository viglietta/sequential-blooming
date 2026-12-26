import Blooming.GridMachine

namespace Bloom.Dilate
open Complexity Bridge.TapeSpace Search
open ConvexUnfolding.SectionE.RegisteredPairMaps

theorem integer_blooming_reduction (A : Language) (h : InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ n, ∃ d : Angular.Supplied (n+16),
      d.word = f w ∧ integerVertices d.drawing ∧ d.optimal ∧
      Nonempty (Plan.Shape (n:=n) d.drawing.solid) ∧
      d.sequence.length = n+17 ∧ ∀ m, A w ↔ Target.Wins d.drawing m := by
  obtain ⟨f,t,r⟩ := blooming_reduction A h
  obtain ⟨g,p,c⟩ := supplied_machine
  refine ⟨_,p.comp t,fun w => ?_⟩
  obtain ⟨n,d,e,o,s,l,b⟩ := r w
  refine ⟨n,integral d,(c d).symm.trans (congrArg g e),integral_vertices d,
    (integral_optimal d).mpr o,integral_shape d s,l,fun m => ?_⟩
  rw [Target.Wins,integral_legal]
  exact b m

def IntegerComplete (m : Mode) : Prop :=
  (∃ L : Language, InPSPACE L ∧ ∀ {n}, ∀ d : Target.Drawing n,
    integerVertices d → (L d.word ↔ Target.Wins d m)) ∧
  (∀ A : Language, InPSPACE A → ∃ f : Word → Word, PolyTime f ∧
    ∀ w, ∃ n, ∃ d : Target.Drawing n, d.word = f w ∧ integerVertices d ∧
      (A w ↔ Target.Wins d m))

def IntegerSuppliedComplete (m : Mode) : Prop :=
  (∃ L : Language, InPSPACE L ∧ ∀ {n}, ∀ d : Angular.Supplied n,
    integerVertices d.drawing → (L d.word ↔ Target.Wins d.drawing m)) ∧
  (∀ A : Language, InPSPACE A → ∃ f : Word → Word, PolyTime f ∧
    ∀ w, ∃ n, ∃ d : Angular.Supplied n, d.word = f w ∧ integerVertices d.drawing ∧
      d.optimal ∧ (A w ↔ Target.Wins d.drawing m))

theorem integer_blooming_complete (m : Mode) :
    IntegerSuppliedComplete m ∧ IntegerComplete m := by
  obtain ⟨L,p,a⟩ := (blooming_complete.1 m).1
  obtain ⟨M,q,b⟩ := (blooming_complete.2 m).1
  refine ⟨⟨⟨L,p,fun {_} d _ => a d⟩,?_⟩,⟨⟨M,q,fun {_} d _ => b d⟩,?_⟩⟩
  · intro A h
    obtain ⟨f,t,r⟩ := integer_blooming_reduction A h
    refine ⟨f,t,fun w => ?_⟩
    obtain ⟨n,d,e,v,o,_,_,y⟩ := r w
    exact ⟨_,d,e,v,o,y m⟩
  · intro A h
    obtain ⟨f,t,r⟩ := integer_blooming_reduction A h
    refine ⟨_,firstWord_polyTime.comp t,fun w => ?_⟩
    obtain ⟨n,d,e,v,_,_,_,y⟩ := r w
    refine ⟨_,d.drawing,?_,v,y m⟩
    rw [Function.comp_apply,← e,Angular.Supplied.word,firstWord_pair]

end Bloom.Dilate

import Blooming.GridFamily
import Blooming.ScaleWord

namespace Bloom.Dilate
open Search.Binary.Gen Complexity
open ConvexUnfolding.SectionE.RegisteredPairMaps

noncomputable def grid {n : Nat} (d : Target.Drawing n) : Target.Drawing n :=
  drawing (factor d.vertices) (factor_pos _) d

theorem grid_vertices {n : Nat} (d : Target.Drawing n) :
    integerVertices (grid d) := factor_grid d.vertices

theorem grid_legal {n : Nat} (d : Target.Drawing n) (m : Search.Mode) :
    Search.legal (grid d).solid m = Search.legal d.solid m :=
  legal _ (factor_pos _) d m

theorem grid_machine :
    ∃ f : Word → Word, PolyTime f ∧ ∀ {n : Nat} (d : Target.Drawing n),
      f d.word = (grid d).word := by
  let A := Σ k : Nat, Target.Drawing k
  let v (x : A) := x.2.word
  have h := Fast.self v
  have q := factor_time (d:=fun x : A => x.2) h
  obtain ⟨f,t,k⟩ := scale_time (d:=fun x : A => x.2) h q
  exact ⟨f,t,fun {n} d => k ⟨n,d⟩⟩

theorem supplied_machine :
    ∃ f : Word → Word, PolyTime f ∧ ∀ {n : Nat} (a : Angular.Supplied n),
      f a.word = (integral a).word := by
  obtain ⟨g,p,k⟩ := grid_machine
  refine ⟨_,Bridge.GateInit.pair_poly (p.comp firstWord_polyTime) secondWord_polyTime,?_⟩
  intro n a
  simp only [Angular.Supplied.word,Function.comp_apply,firstWord_pair,secondWord_pair,k]
  rfl

end Bloom.Dilate

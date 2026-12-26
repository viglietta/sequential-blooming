import Blooming.SignedCircuit
import Blooming.Conclusion
import Bloom.LongSpectrum

namespace Bloom.Signed
open MachineGraph
open SingleCut (Instance)
variable {n : Nat} (I : Instance n)
abbrev register := (testE I).test (tagS n) (tagT n)

theorem graph : Logic.Graph (register I) (adjacent I) (start n) (stop n) := by
  refine Digits.Expr.graph _ _ _ _ _ _ (fun x y => test_eval x y I) symmetry
    (.inl ⟨rfl,.inl rfl⟩) (.inl ⟨rfl,.inr (.inl rfl)⟩) ?_ ?_ ?_ ?_
  · simp [start]
  · simp [stop]
  · intro x y e h
    rcases allowed e with a|rfl|a
    · exact a
    · simp [stop,tagS,tagT] at h
    · exact False.elim (Bool.false_ne_true (a.1.symm.trans h))
  · intro x y e h
    rcases allowed (symmetry e) with rfl|a|a
    · simp [start,tagS,tagT] at h
    · exact a
    · exact False.elim (Bool.false_ne_true (a.2.symm.trans h))

theorem register_iff : I.canReverse ↔ Puzzle (register I) :=
  (reverse_iff I).trans (Logic.walk_iff_edits (graph I))

theorem spectrum (k : Nat) : Logic.FeasibleCount (register I) k ↔
    Count (adjacent I) (fun _ _ => 1) (start n) (stop n) k ∧ k % 2 = 1 :=
  Logic.feasible_iff (graph I)

open Bridge
theorem signed_source (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Complexity.Word → NCLWord.Input, Complexity.PolyTime (fun w => NCLWord.encode (i w).2) ∧
      ∀ w, A w ↔ Puzzle (register (i w).2) := by
  obtain ⟨i,time,h⟩ := TwoRows.signed_hard A h
  exact ⟨i,time,fun w => (h w).trans (register_iff _)⟩

def Geometry : Prop :=
  ∃ g : Complexity.Word → Complexity.Word, Complexity.PolyTime g ∧
    ∀ (i : NCLWord.Input), ∃ a : Final.Construction (register i.2),
      a.word = g (NCLWord.encode i.2)

theorem reduction (geo : Geometry) (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ w, ∃ j, ∃ d : Target.Drawing j, d.word = f w ∧ ∀ mode, A w ↔ Target.Wins d mode := by
  obtain ⟨g,fast,physical⟩ := geo
  obtain ⟨i,time,ans⟩ := signed_source A h
  refine ⟨_,fast.comp time,fun w => ?_⟩
  obtain ⟨a,b⟩ := physical (i w)
  obtain ⟨d,e,⟨transfer⟩⟩ := a.realizes (graph _)
  exact ⟨_,d,e.trans b,fun mode => (ans w).trans (Target.answer transfer (graph _) mode)⟩

theorem conditional (geo : Geometry) (arith : TapeSpace.InPSPACE Search.Binary.Language) :
    Target.Goal := by
  intro mode
  refine ⟨Search.Binary.upper_of_single arith mode,?_⟩
  intro A h
  obtain ⟨f,time,e⟩ := reduction geo A h
  refine ⟨f,time,fun w => ?_⟩
  obtain ⟨j,d,code,a⟩ := e w
  exact ⟨j,d,code,a mode⟩

end Bloom.Signed

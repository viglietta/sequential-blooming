import Blooming.CompactBits
import Blooming.CompactOpening
import Blooming.CompactLatch
import Blooming.SignedSource

namespace Bloom.Compact.Latch
open Logic Bridge
open SingleCut (Instance)
variable {n : Nat} (I : Instance n)

theorem data_size : N (register I) = 10*n + 4*I.nodes.length + 44 := by
  rw [register,data_count,length]
  omega

theorem hinge_size : N (register I) + 16 = 10*n + 4*I.nodes.length + 60 := by
  rw [data_size]

theorem one_pause : Spare.Shortcut (register I) (stop (exit I)) :=
  shortcut _ _ _ (entry_ok I) (exit_ok I)

theorem fixed_source (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Complexity.Word → NCLWord.Input, Complexity.PolyTime (fun w => NCLWord.encode (i w).2) ∧
      ∀ w, A w ↔ SingleCut.Reach (reversal (net (i w).2)) (entry (i w).2) (exit (i w).2) := by
  obtain ⟨i,time,h⟩ := TwoRows.signed_hard A h
  exact ⟨i,time,fun w => (h w).trans (latch _)⟩

theorem signed_source (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Complexity.Word → NCLWord.Input, Complexity.PolyTime (fun w => NCLWord.encode (i w).2) ∧
      ∀ w, A w ↔ Puzzle (register (i w).2) := by
  obtain ⟨i,time,h⟩ := TwoRows.signed_hard A h
  exact ⟨i,time,fun w => (h w).trans (answer _)⟩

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

end Bloom.Compact.Latch

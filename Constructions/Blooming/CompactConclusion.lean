import Blooming.CompactBinary

namespace Bloom.Compact.Emit
open Bridge Complexity Search.Binary.Gen

theorem graph (d : Fixed) : Logic.Graph (register d) (adjacent d.G d.a d.b)
    (Compact.start d.a) (Compact.stop d.b) :=
  Compact.graph d.G d.a d.b d.ha d.hb

theorem shortcut (d : Fixed) : Spare.Shortcut (register d) (Compact.stop d.b) :=
  Compact.shortcut d.G d.a d.b d.ha d.hb

theorem from_marked : Fast original (fun i => output (fixed i)) :=
  print.via fixed transducer

def Geometry : Prop :=
  ∃ g : Word → Word, PolyTime g ∧ ∀ i : NCLWord.Input,
    ∃ a : Final.Construction (register (fixed i)), a.word = g (output (fixed i))

theorem transfer (geo : Geometry) : Latch.Geometry := by
  obtain ⟨u,fast,code⟩ := from_marked
  obtain ⟨g,time,h⟩ := geo
  refine ⟨g ∘ u,time.comp fast,fun i => ?_⟩
  obtain ⟨a,e⟩ := h i
  refine ⟨a,e.trans ?_⟩
  change g (output (fixed i)) = g (u (original i))
  rw [code]

theorem reduction (geo : Geometry) (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧
      ∀ w, ∃ j, ∃ d : Target.Drawing j, d.word = f w ∧ ∀ mode, A w ↔ Target.Wins d mode :=
  Latch.reduction (transfer geo) A h

theorem conditional (geo : Geometry) (real : TapeSpace.InPSPACE Search.Binary.Language) :
    Target.Goal := Latch.conditional (transfer geo) real

end Bloom.Compact.Emit

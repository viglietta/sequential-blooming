import Blooming.PlanEngine
import Blooming.PlanSize
import Blooming.CompactConclusion

namespace Bloom.Plan
open Bridge Compact Compact.Emit
noncomputable section
variable (d : Fixed)

def command := label (selector d.G d.a d.b) (Compact.fraction d.G d.a d.b)
  (instructions d.G d.a d.b)

def digits := budget d.m d.G.length + 27 + 2*(Logic.N (register d)+1)
def H := hinges d.G d.a d.b

theorem instructions_size :
    (instructions d.G d.a d.b).Perm
      (selector d.G d.a d.b :: List.finRange (H d)) ∧
    (instructions d.G d.a d.b).length = H d+1 ∧
    (command d).length ≤ (H d+3)*(2*(H d+1).log2+3) + 4*digits d+3 ∧
    digits d ≤ 5 * H d := by
  have bit := (final_prepared d.G d.a d.b d.ha d.hb).off
  have size : (instructions d.G d.a d.b).length = H d+1 :=
    instruction_count _ _ _ _ bit
  have z := fraction_ok d.G d.a d.b d.ha d.hb
  obtain ⟨lo,hi⟩ := stop_size _ _ (total_bits d.G d.a d.b) z.1 z.2
  refine ⟨plan_perm _ _ _ _ bit,size,word_size (k:=digits d) _ _ _ size (by unfold digits;omega) lo hi,?_⟩
  unfold digits H register budget
  rw [hinge_count,data_count]
  omega

def Numerical :=
  ∃ g : Complexity.Word → Complexity.Word, Complexity.PolyTime g ∧
    ∀ i : NCLWord.Input, ∃ a : Engine (fixed i), a.word = g (output (fixed i))

theorem transfer (geo : Numerical) : Plan.Geometry := by
  obtain ⟨g,t,r⟩ := geo
  obtain ⟨u,fast,code⟩ := from_marked
  refine ⟨g ∘ u,t.comp fast,fun i => ?_⟩
  obtain ⟨a,h⟩ := r i
  refine ⟨a.model,h.trans ?_⟩
  change g (output (fixed i)) = g (u (original i))
  rw [code]

theorem hard_numeric (geo : Numerical) (mode : Search.Mode) : Hard mode :=
  hardness (transfer geo) mode

theorem complete_numeric (geo : Numerical)
    (arith : TapeSpace.InPSPACE Search.Binary.Language) : Goal ∧ Target.Goal :=
  Plan.conditional (transfer geo) arith

end
end Bloom.Plan

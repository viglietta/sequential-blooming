import Blooming.SweepEnd
import Blooming.RealSpaceBits

namespace Bloom.Search.Binary.Turn
open Bridge Complexity RealSpace ConvexUnfolding SectionE.RegisteredPairMaps
variable {n : Nat}

def boundedTurn (m : Mode) (w : Word) :=
  routine (fun {_} => Budget.contact (firstWord w).length) m w

theorem agreement (d : Target.Drawing n) (m : Mode) (s : Pose n) (i : Fin n) :
    boundedTurn m (code d.word s (toggle s i)) = exactSolve d.packet m s i := by
  rw [boundedTurn,routine_ok,code,firstWord_pair,Budget.contact_eq]

def bitSearch (m : Mode) :=
  ControllerRun.verdict (tests (boundedTurn m))

theorem bitSearch_iff (d : Target.Drawing n) (m : Mode) :
    bitSearch m d.word = true ↔ Target.Wins d m :=
  checkPairs (mode:=m) exact_ok (fun a => agreement a m) d

def LocalSpace (m : Mode) :=
  ∃ L : Complexity.Language, TapeSpace.InPSPACE L ∧ ∀ {j}, ∀ (d : Target.Drawing j) (s : Pose j) (i : Fin j),
    L (code d.word s (toggle s i)) ↔ boundedTurn m (code d.word s (toggle s i)) = true

theorem member_bits {m : Mode} (h : LocalSpace m) : Target.Member m := by
  obtain ⟨L,space,ans⟩ := h
  apply upperPairs exact_ok space
  intro j d s i
  rw [ans,agreement]

theorem complete_bits (g : Angular.Numerical) (h : ∀ m, LocalSpace m) :
    Angular.Goal ∧ Target.Goal :=
  ⟨fun m => ⟨Angular.member (member_bits (h m)),Angular.hard g m⟩,
    fun m => ⟨member_bits (h m),Angular.bare g m⟩⟩

end Bloom.Search.Binary.Turn

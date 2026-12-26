import Blooming.SweepTape
import Blooming.CornerAngle

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
variable {n : Nat}

def blocked (mode : Mode) := routine RealSpace.exactSolve mode
def decideWord (mode : Mode) :=
  ControllerRun.verdict (tests (blocked mode))

theorem turn (d : Target.Drawing n) (m : Mode) (s : Pose n) (i : Fin n) :
    blocked m (code d.word s (toggle s i)) = false ↔ legal d.solid m s i := by
  rw [blocked,routine_ok,← Bool.not_eq_true,RealSpace.exact_iff d.correct,not_not]

theorem correct (d : Target.Drawing n) (mode : Mode) :
    decideWord mode d.word = true ↔ Target.Wins d mode :=
  check (mode:=mode) exact_ok (fun _ => Iff.rfl) d

theorem reach {r : Packet n} {D : Spatial.Solid n} (rep : Represents r D)
    (mode : Mode) (a b : Pose n) :
    Sweep.search (RealSpace.exactSolve r mode) a b = true ↔ Walk (Motion.Arc (legal D mode)) a b :=
  Sweep.search_iff (RealSpace.exact_iff rep mode) a b

def supplied (mode : Mode) (w : Word) := decideWord mode (firstWord w)

theorem supplied_angle (d : Angular.Supplied n) (mode : Mode) :
    supplied mode d.word = true ↔ Target.Wins d.drawing mode := by
  rw [supplied,Angular.Supplied.word,firstWord_pair,correct]

theorem supplied_tangent (d : Plan.Supplied n) (mode : Mode) :
    supplied mode d.word = true ↔ Target.Wins d.drawing mode := by
  rw [supplied,Plan.Supplied.word,firstWord_pair,correct]

def SpaceBound := ∀ mode, TapeSpace.InPSPACE (Query RealSpace.exactSolve mode)

theorem angular (g : Angular.Numerical) (t : SpaceBound) : Angular.Goal ∧ Target.Goal :=
  ⟨fun m => ⟨Angular.member (membership (t m)),Angular.hard g m⟩,
   fun m => ⟨membership (t m),Angular.bare g m⟩⟩

theorem tangent (g : Plan.Numerical) (t : SpaceBound) : Plan.Goal ∧ Target.Goal :=
  ⟨fun m => ⟨Plan.member (membership (t m)),Plan.hard_numeric g m⟩,
   fun m => ⟨membership (t m),Plan.bare (Plan.transfer g) m⟩⟩

end Bloom.Search.Binary.Turn

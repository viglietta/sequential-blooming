import Blooming.RealSpaceSturm
import Blooming.SearchJobs

namespace Bloom.Search.Sweep
open SingleCut Bridge Spatial
open Binary (candidate candidate_eq)
variable {n : Nat}

def arc (blocked : Pose n → Fin n → Bool) (s z : Pose n) : Bool :=
  match candidate s z with
  | none => false
  | some i => !blocked s i

def search (blocked : Pose n → Fin n → Bool) (s z : Pose n) : Bool :=
  Space.path (arc blocked) (Masks.decode n) n s z

variable {D : Solid n} {mode : Mode} {blocked : Pose n → Fin n → Bool}

theorem arc_iff (ok : ∀ s i, blocked s i = true ↔ ¬legal D mode s i) (s z : Pose n) :
    arc blocked s z = true ↔ Motion.Arc (legal D mode) s z := by
  rw [arc]
  cases e : candidate s z with
  | none =>
    refine ⟨by simp,fun ⟨i,h,_⟩ => ?_⟩
    exact False.elim (by rw [(candidate_eq ..).mpr h] at e; contradiction)
  | some i =>
    have eq := (candidate_eq ..).mp e
    have one : Motion.Arc (legal D mode) s z ↔ legal D mode s i := by
      refine ⟨fun ⟨j,h,g⟩ => ?_,fun g => ⟨i,eq,g⟩⟩
      have ne := Option.some.inj (((candidate_eq ..).mpr h).symm.trans e)
      exact ne ▸ g
    dsimp only
    rw [one,Bool.not_eq_true',←Bool.not_eq_true,ok,not_not]

theorem search_iff (ok : ∀ s i, blocked s i = true ↔ ¬legal D mode s i) (s z : Pose n) :
    search blocked s z = true ↔ Walk (Motion.Arc (legal D mode)) s z := by
  rw [search,Space.path_iff _ _ _ Masks.surjective]
  constructor
  · intro h
    induction h with
    | refl => exact .stay _
    | step e _ ih => exact .step ((arc_iff ok _ _).mp e) ih
  · intro h
    induction h with
    | stay => exact .refl _
    | step e _ ih => exact .step ((arc_iff ok _ _).mpr e) ih

theorem reach {r : Packet n} (rep : Represents r D) (m : Mode) (s z : Pose n) :
    search (RealSpace.solve r m) s z = true ↔ Walk (Motion.Arc (legal D m)) s z :=
  search_iff (RealSpace.solve_iff rep m) s z

theorem wins (m : Mode) (d : Target.Drawing n) :
    search (RealSpace.solve d.packet m) (folded n) (flat n) = true ↔ Target.Wins d m :=
  reach d.correct m _ _

end Bloom.Search.Sweep

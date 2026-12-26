import Blooming.SweepRead
import Blooming.FeasibleList
import Blooming.RealSpaceExact

namespace Bloom.Search.Binary.Turn
open Bridge Complexity SingleCut
open Spatial
variable {n : Nat} {mode : Mode} {F : Method}

def Correct (F : Method) :=
  ∀ {k} {r : Packet k} {D : Solid k}, Represents r D → ∀ m s i,
    F r m s i = true ↔ ¬legal D m s i

def Query (F : Method) (m : Mode) (w : Word) : Prop := routine F m w = true

theorem checkPairs (ok : Correct F) {f : Word → Bool}
    (spec : ∀ {j}, ∀ (d : Target.Drawing j) s i,
      f (code d.word s (toggle s i)) = F d.packet mode s i)
    (d : Target.Drawing n) :
    ControllerRun.verdict (tests f) d.word = true ↔ Target.Wins d mode := by
  have eq : (fun s t : Pose n => Local.answer (f (code d.word s t)) s t) =
      Sweep.arc (F d.packet mode) := by
    funext s t
    unfold Local.answer Sweep.arc
    cases e : candidate s t with
    | none => rfl
    | some i =>
      have h := (candidate_eq _ _ _).mp e
      have same : f (code d.word s t) = F d.packet mode s i := by
        rw [h,spec]
      rw [same]
      rfl
  rw [ControllerRun.verdict]
  unfold tests
  rw [parse_ok]
  dsimp only
  rw [eq]
  exact Sweep.search_iff (ok d.correct mode) _ _

theorem check (ok : Correct F) {f : Word → Bool}
    (spec : ∀ w, f w = true ↔ Query F mode w)
    (d : Target.Drawing n) :
    ControllerRun.verdict (tests f) d.word = true ↔ Target.Wins d mode := by
  apply checkPairs ok _ d
  intro j d s i
  apply Bool.eq_iff_iff.mpr
  rw [spec,Query,routine_ok]

theorem upperPairs (ok : Correct F) {L : Complexity.Language} (localSpace : TapeSpace.InPSPACE L)
    (answers : ∀ {j}, ∀ (d : Target.Drawing j) s i,
      L (code d.word s (toggle s i)) ↔ F d.packet mode s i = true) :
    Target.Member mode := by
  obtain ⟨p⟩ := Alternatives.exists_routine localSpace
  let service : Driver.Service mode :=
    ⟨issue, fun l => 5*l+2,
      ((PolynomialBound.constant 5).mul PolynomialBound.identity).add (PolynomialBound.constant 2),
      size,p.init,p.update,p.answer,p.c,p.k,p.init_time,p.step_time,p.trace,tests p.answer,
      change p.answer mode,checkPairs ok (fun d s i =>
        Bool.eq_iff_iff.mpr ((p.spec _).trans (answers d s i)))⟩
  exact Driver.transfer service
    ⟨Driver.start_time,Driver.output_time,issue_time,Local.next_time mode⟩

theorem upper (ok : Correct F) (localSpace : TapeSpace.InPSPACE (Query F mode)) :
    Target.Member mode := by
  apply upperPairs ok localSpace
  intro j d s i
  rw [Query,routine_ok]

theorem exact_ok : Correct RealSpace.exactSolve := fun rep => RealSpace.exact_iff rep

theorem membership (h : TapeSpace.InPSPACE (Query RealSpace.exactSolve mode)) :
    Target.Member mode := upper exact_ok h

end Bloom.Search.Binary.Turn

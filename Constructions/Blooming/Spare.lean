import Blooming.SpareLoop
import Blooming.Reduction
import Blooming.ScaleBasic

namespace Bloom.Spare
open Logic
variable {m : Nat} {A : Type} [DecidableEq A]
  {t : Test m A} {adj : Word m → Word m → Prop} {s f : Word m}
  {i : A} {a : A → Bool}

def Inputs (t : Test m A) (i : A) :=
  1 ≤ (t.T:ℝ) ∧ 2 ≤ (weight t i:ℝ) ∧
  (t.T:ℝ)+(weight t i:ℝ) ≤ (K t:ℝ) ∧
  100*((K t:ℝ)+1) < (M t:ℝ)

theorem Prepared.inputs (y : Prepared t f i a) (b : Bounds t) : Inputs t i := by
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast b.pos
  · exact_mod_cast y.enough
  · exact_mod_cast y.room
  · exact_mod_cast big b

theorem checked (p : Digits.Expr m) (u v : Fin m)
    (g : Graph (p.test u v) adj s f) (ne : f ≠ s)
    (aux : Digits.Aux p.nodes p.cnf.length → Bool)
    (check : ell (p.test u v) (put true f f aux) = (p.test u v).T) :
    Prepared (p.test u v) f (bit p) aux ∧ Inputs (p.test u v) (bit p) := by
  have y := (reserve p u v).prepare g ne check
  exact ⟨y,y.inputs g.bounds⟩

def Ready (t : Test m A) (f : Word m) :=
  ∃ i, Reserve t i ∧ Inputs t i ∧ ∃ a, Prepared t f i a

theorem ready (p : Digits.Expr m) (u v : Fin m)
    (g : Graph (p.test u v) adj s f) (ne : f ≠ s) : Ready (p.test u v) f := by
  have r := reserve p u v
  obtain ⟨a,h⟩ := r.target g ne
  exact ⟨_,r,h.inputs g.bounds,a,h⟩

open MachineGraph Complexity SAT Bridge Bridge.Sim
set_option maxHeartbeats 3000000
theorem program_ready (n : Nat) (I F : CNF) :
    Ready (program n I F) (stop n) := by
  refine ready (circuit I F n) (tagS n) (tagT n) (programGraph ..) ?_
  intro h
  have k := congrFun h (tagS n)
  simp [start,stop,tagS,tagT] at k

theorem machine (M : Complexity.Machine) (c k : Nat) (w : Complexity.Word) :
    Ready (tests M c k w) (stop (Bridge.Sim.size M (Bridge.Sim.width c k w))) :=
  program_ready (size M (width c k w)) (initFormula M c k w) (formula M c k w)

end Bloom.Spare

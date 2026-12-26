import Blooming.RealSpaceCountCost
import Complexity.PolynomialBound

namespace Bloom.Search.RealSpace.Budget
open Complexity Spatial

def height (n : Nat) := 9200000 + 69000*(1+30*rows n) + (inputHeight n+1)
def depth (n : Nat) := (height n+1)*((n+1)*(n+1)+5*(n+1)+2)

theorem width_poly : PolynomialBound width := by
  have i := PolynomialBound.identity
  exact i.add (i.mul i)

theorem height_poly : PolynomialBound height := by
  have c := PolynomialBound.constant
  have i := PolynomialBound.identity
  have u : PolynomialBound rows := width_poly.comp (width_poly.comp
    (width_poly.comp (((c 2).mul i).add (c 5))))
  have v : PolynomialBound inputHeight := (c 514).mul ((c 24).add ((c 16).mul i))
  exact ((c 9200000).add ((c 69000).mul ((c 1).add ((c 30).mul u)))).add (v.add (c 1))

theorem depth_poly : PolynomialBound depth := by
  have c := PolynomialBound.constant
  have i := PolynomialBound.identity.add (c 1)
  exact (height_poly.add (c 1)).mul (((i.mul i).add ((c 5).mul i)).add (c 2))

variable {n : Nat} {r : Packet n} {D : Solid n}

def run (f : Ask) (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) : Bool :=
  (systems r m s i).any fun q => solveAt f (Sentence.combine q)

theorem sufficient {f : Ask} (e : Exact r (height n) f) (m : Mode) (s : Pose n) (i : Fin n) :
    run f r m s i = exactSolve r m s i := by
  apply any_eq
  intro q hq
  obtain ⟨l,d⟩ := clause_cost m s i hq
  exact l.solveAt (by omega) e (by unfold height;omega)

def order (u : ℚ) : Ordering := if u < 0 then .lt else if u = 0 then .eq else .gt

def smallOnly (r : Packet n) (test : Radical.Code → Ordering) : Prop :=
  ∀ c : Radical.Code, c.depth ≤ depth n →
    (∃ s : List ℚ, (∀ q ∈ s, Literal r q) ∧ c.Uses s) → test c = order c.run

def evalWith (test : Radical.Code → Ordering) : Ask := fun x => test x.gate.code

theorem small_exact {test : Radical.Code → Ordering} (h : smallOnly r test) :
    Exact r (height n) (evalWith test) := by
  intro x hx
  exact (h _ hx.depth ⟨x.inputs,hx.2.2,x.gate_uses⟩).trans
    (congrArg order x.gate.correct)

theorem strict {test : Radical.Code → Ordering} (h : smallOnly r test)
    (rep : Represents r D) (s : Pose n) (i : Fin n) :
    run (evalWith test) r .strict s i = false ↔ D.motion.Strict s i := by
  rw [sufficient (small_exact h),exactStrict rep]

theorem weak {test : Radical.Code → Ordering} (h : smallOnly r test)
    (rep : Represents r D) (s : Pose n) (i : Fin n) :
    run (evalWith test) r .weak s i = false ↔ D.motion.Weak s i := by
  rw [sufficient (small_exact h),exactWeak rep]

end Bloom.Search.RealSpace.Budget

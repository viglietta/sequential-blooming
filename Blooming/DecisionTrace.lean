import Blooming.DecisionStep
import Blooming.SearchUpper

namespace Bloom.Search.Binary.Tape
open Complexity Bridge
variable {M : Machine} {g : Word → Word}

def size (M : Machine) (k : Nat) := 2*M.states + 3 + 4*k

theorem simulate (correct : ∀ c : Config M, g (data c) = emit c)
    {b : Bool} {t : Complexity.Tape} {p k : Nat} (large : size M k ≤ p)
    {c : Config M} {n : Nat} (stop : Complexity.run M n c = some (b,t))
    (fit : ∀ i, (evolve M i (.running c)).tape.size ≤ k) :
    Cycle.Trace g p (data c) b := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    have small : (data c).length ≤ p := by
      have f : c.tape.size ≤ k := fit 0
      have h := data_size c
      unfold size at large
      omega
    have gstep := correct c
    unfold emit at gstep
    rw [Complexity.run] at stop
    cases e : M.code c.state c.tape.read with
    | halt a =>
      rw [e] at gstep stop
      have eq : a = b := congrArg Prod.fst (Option.some.inj stop)
      subst a
      exact .finish small gstep
    | step a d q =>
      rw [e] at gstep stop
      refine .next small gstep (ih (c:=⟨q,(c.tape.write a).move d⟩) stop ?_)
      intro i
      simpa only [evolve,Complexity.tick,Complexity.step,e] using fit (i+1)

theorem power (M : Machine) {f : Nat → Nat} (p : PolynomialBound f) :
    PolynomialBound (fun k => size M (f k)) :=
  (PolynomialBound.constant (2*M.states+3)).add ((PolynomialBound.constant 4).mul p)

theorem accepts {x : Word} {n : Nat} {b : Bool} {t : Complexity.Tape}
    (stop : runInput M n x = some (b,t)) : b = true ↔ Accepts M x := by
  constructor
  · rintro rfl
    exact ⟨n,t,stop⟩
  rintro ⟨n',t',h⟩
  exact congrArg Prod.fst (run_deterministic M (Complexity.initial M x)
    (fuel:=n) (fuel':=n') stop h)

theorem checkpoints {L : Complexity.Language} (h : TapeSpace.InPSPACE L) :
    ∃ (init update : Word → Word) (answer : Word → Bool) (c k : Nat),
    PolyTime init ∧ PolyTime update ∧
    (∀ x, Cycle.Trace update (powerBound c k x.length) (init x) (answer x)) ∧
    (∀ x, answer x = true ↔ L x) := by
  obtain ⟨M,⟨halt,p,pbound,fit⟩,ok⟩ := h
  obtain ⟨c,k,big⟩ := power M pbound
  obtain ⟨g,fast,corr⟩ := step_time M
  choose n b t stop using halt
  exact ⟨_,g,b,c,k,init_time M,fast,
    fun x => simulate corr (big x.length) (n:=n x) (stop x) (fit x),
    fun x => (accepts (M:=M) (x:=x) (n:=n x) (stop x)).trans (ok x).symm⟩

end Bloom.Search.Binary.Tape

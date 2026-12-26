import Blooming.FeasibleList

namespace Bloom.Search.Binary.Alternatives
open Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SingleCut

variable {L : Complexity.Language} (P : Routine L)
    {a b e : Bool} {u q t x : Word} {n : Nat}

def bound (n : Nat) := 4 + 2*n + powerBound P.c P.k n

theorem bound_poly : PolynomialBound (bound P) :=
  ((PolynomialBound.constant 4).add ((PolynomialBound.constant 2).mul
    PolynomialBound.identity)).add (PolynomialBound.power _ _)

theorem outer_size (h : u.length ≤ n) : (outer a u).length ≤ bound P n := by
  simp only [bound,outer,List.length_cons]
  omega

theorem inner_size (h : t.length ≤ n)
    (v : x.length ≤ powerBound P.c P.k n) : (inner a t x).length ≤ bound P n := by
  simp only [bound,inner,List.length_cons,pairWords_length]
  omega

theorem service (h : t.length ≤ n) (k : q.length ≤ n)
    (run : Cycle.Trace P.update (powerBound P.c P.k q.length) x e)
    (cont : Cycle.Trace (step P) (bound P n) (outer (a || e) t) b) :
    Cycle.Trace (step P) (bound P n) (inner a t x) b := by
  have m := powerBound_mono P.c P.k k
  induction run with
  | @finish x y small out =>
    refine .next (inner_size P h (le_trans small m)) ?_ cont
    cases y <;> simp [step,work,out,outer]
  | next small out _ ih =>
    refine .next (inner_size P h (le_trans small m)) ?_ (ih cont)
    simp [step,inner,work,out]

theorem trace (w : Word) (seen : Bool) (h : w.length ≤ n) :
    ∃ b, Cycle.Trace (step P) (bound P n) (outer seen w) b ∧ (b = true ↔ Accept L seen w) := by
  induction w using (measure (fun u : Word => u.length)).wf.induction generalizing seen with
  | h w ih =>
    have size := outer_size P (a:=seen) h
    cases w with
    | nil =>
      exact ⟨seen,.finish size (by simp [step,parse]),(nil _).symm⟩
    | cons a u =>
      cases a with
      | false =>
        exact ⟨false,.finish size (by simp [step,parse]),by simp [bad]⟩
      | true =>
        by_cases ok : pairWords (firstWord u) (secondWord u) = u
        · generalize eq : firstWord u = q at ok
          generalize et : secondWord u = t at ok
          subst u
          have hn := h
          simp only [List.length_cons,pairWords_length] at hn
          have sm : (measure (fun u : Word => u.length)).rel t
              (true::pairWords q t) := by
            change t.length < (true::pairWords q t).length
            rw [List.length_cons,pairWords_length]
            omega
          obtain ⟨b,r,c⟩ := ih t sm (seen || P.answer q) (by omega)
          refine ⟨b,.next size ?_ (service P (q:=q) (by omega) (by omega) (P.trace q) r),
            c.trans (cons _ _ _ _ (P.spec _)).symm⟩
          simp [step,parse,inner]
        · refine ⟨false,.finish size ?_,?_⟩
          · simp [step,parse,ok]
          · simp [truncated seen u ok]

theorem closed (h : TapeSpace.InPSPACE L) :
    TapeSpace.InPSPACE (Accept L false) := by
  obtain ⟨R⟩ := exists_routine h
  choose result run spec using fun w : Word => trace R w false (n:=w.length) le_rfl
  have eq : Accept L false = fun w => result w = true := funext fun w => propext (spec w).symm
  rw [eq]
  exact Cycle.space (L:=result) boot_time (step_time R) (bound_poly R) run

end Bloom.Search.Binary.Alternatives

namespace Bloom.Search.Binary
open Bridge

theorem disjunction_of_single (h : TapeSpace.InPSPACE Language) :
    TapeSpace.InPSPACE Disjunction := by
  have eq : Disjunction = Alternatives.Accept Language false := by
    funext w
    simp [Disjunction, Alternatives.Accept]
  rw [eq]
  exact Alternatives.closed h

theorem upper_of_single (real : TapeSpace.InPSPACE Language) (mode : Mode) :
    Target.Member mode := upper_of_space (disjunction_of_single real) mode

end Bloom.Search.Binary

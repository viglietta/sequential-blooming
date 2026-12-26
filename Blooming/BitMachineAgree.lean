import Blooming.BitMachineTotal
import Blooming.PlanInput

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)
namespace Total
open Budget (waitFor)
variable {f : Word → Word} {x c : Word} {p n : Nat} {a b : Bool}

theorem safe (r : Cycle.Trace f p x b) (size : p ≤ c.length)
    (fuel : waitFor f (Controller.value c) x = some b)
    (t : Cycle.Trace (step f) n (wrap c x) a) : a = b := by
  induction r generalizing c with
  | @finish x b small done =>
    have pos : Controller.value c ≠ 0 := by intro e;rw [e] at fuel;contradiction
    have h : step f (wrap c (false::x)) = [true,b] := by
      rw [step_wrap,List.take_of_length_le (small.trans size),done]
      simp [pos]
    cases t with
    | finish _ e =>
      rw [wrap] at h
      rw [h] at e
      exact (List.cons.inj (List.cons.inj e).2).1.symm
    | next _ e => rw [wrap] at h;rw [h] at e;simp at e
  | @next x y b small go _ ih =>
    have pos : Controller.value c ≠ 0 := by intro e;rw [e] at fuel;contradiction
    let d := Controller.field c.length (Controller.value c-1)
    have h : step f (wrap c (false::x)) = wrap d (false::y) := by
      rw [step_wrap,List.take_of_length_le (small.trans size),go]
      simp only [pos,ite_false,List.headD_cons,Bool.false_eq_true,d]
    have u : waitFor f (Controller.value d) (false::y) = some b := by
      rw [decrease]
      conv at fuel => arg 1;arg 2;rw [show Controller.value c = Controller.value c - 1 + 1 by omega]
      simpa only [waitFor,go] using fuel
    rw [wrap,wrap] at h
    cases t with
    | finish _ e => rw [h] at e;simp at e
    | next _ e rest =>
      rw [h] at e
      exact ih (c:=d) (by simpa [d,Controller.length_field] using size) u
        (by rw [wrap,(List.cons.inj e).2];exact rest)

end Total

variable {X : Type} {w : X → Word}

theorem Can.service {b : X → Bool} (s : Service w b) : Can w (fun x => b x = true) := by
  obtain ⟨c,k,m⟩ := s.poly
  let bound := fun n => 3*(powerBound c k n + 2) + 2
  have poly : PolynomialBound bound :=
    ((PolynomialBound.constant 3).mul ((PolynomialBound.power c k).add
      (PolynomialBound.constant 2))).add (PolynomialBound.constant 2)
  have run (v : Word) :
      ∃ a, Cycle.Trace (Total.step s.tick) (bound v.length) (Total.start c k s.init v) a := by
    apply Total.trace
    simp only [bound,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  choose a trace using run
  refine ⟨_,Cycle.space (Total.start_fast c k s.start_time) (Total.step_fast s.step_time)
    poly trace,?_⟩
  intro x
  have ext := Plan.larger (s.trace x) (m _)
  have e : a (w x) = b x := by
    unfold Total.start at trace
    refine Total.safe ext ?_ ?_ (trace (w x))
    · simp;omega
    rw [Total.value_start]
    exact Budget.run_trace ext
  rw [e]

end Bloom.Search.Binary.Turn

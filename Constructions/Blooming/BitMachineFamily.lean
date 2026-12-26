import Blooming.BitMachineWidth

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

variable {X : Type} {input : X → Word} {answer : X → Bool}

structure Service (input : X → Word) (answer : X → Bool) where
  init : Word → Word
  tick : Word → Word
  start_time : PolyTime init
  step_time : PolyTime tick
  bound : Nat → Nat
  poly : PolynomialBound bound
  trace : ∀ x, Cycle.Trace tick (bound (input x).length) (init (input x)) (answer x)

theorem Service.space {b : Word → Bool} (s : Service id b) :
    TapeSpace.InPSPACE (fun w => b w = true) :=
  Cycle.space s.start_time s.step_time s.poly s.trace

theorem family {root : X → Expr} {look : Word → Word} {p : Nat → Nat}
    (fast : PolyTime look)
    (get : ∀ x, Reads look (input x) (lookup (root x)))
    (size : PolynomialBound p)
    (small : ∀ x, ∃ u d, 0 < u ∧ Low u d (root x) ∧ u+d ≤ p (input x).length)
    (spec : ∀ x, (root x).val.testBit 0 = answer x) :
    Nonempty (Service input answer) := by
  obtain ⟨c,k,pl⟩ := size
  let width := clock c k
  have t := clock_fast c k
  refine ⟨⟨setup width,update width look,setup_fast t,update_fast t fast,
    bound (powerBound c k),bound_poly (PolynomialBound.power _ _),?_⟩⟩
  intro x
  obtain ⟨u,d,hu,low,le⟩ := small x
  have fit : u+d ≤ (width (input x)).length := by
    rw [show width = clock c k from rfl,clock_length]
    exact le.trans (pl _)
  have am : (root x).Within (2^(width (input x)).length) :=
    (low.1.bound low.2).mono (Nat.pow_le_pow_right (by decide) fit)
  have run := ready am (Nat.one_lt_two_pow (by omega)) low.2 0 (by positivity)
  rw [← spec]
  refine initial_trace (get x) run ?_
  unfold bound
  have h : (width (input x)).length = powerBound c k (input x).length := clock_length ..
  exact bill_le h.le (by omega)

theorem test_low {q : Code} {s : List ℚ} {u : Nat} (hu : 0 < u)
    (fit : FitsList u s) (uses : q.Uses s) (t : Ordering) :
    Low u (calls q.depth) (test q t).expr := by
  have ok : (probe q t).Uses s := ⟨uses,flag_uses ..,flag_uses ..,flag_uses ..⟩
  have e : (probe q t).depth = q.depth + 1 := by simp [probe,Code.depth,flag]
  exact ((low_encode hu fit ok).positive hu).up (by unfold calls;omega)

def Sized (input : X → Word) (q : X → Code) : Prop :=
  ∃ p : Nat → Nat, PolynomialBound p ∧
    ∀ x, ∃ u s, 0 < u ∧ FitsList u s ∧ (q x).Uses s ∧
      u+calls (q x).depth ≤ p (input x).length

theorem serve {q : X → Code} {look : Word → Word} (t : Ordering)
    (fast : PolyTime look)
    (get : ∀ x, Reads look (input x) (test (q x) t).oracle)
    (size : Sized input q) :
    Nonempty (Service input (fun x => decide (order (q x).run = t))) := by
  obtain ⟨p,poly,sm⟩ := size
  refine family (root:=fun x => (test (q x) t).expr) fast ?_ poly ?_ (fun _ => question ..)
  · intro x
    rw [← Cursor.oracle_ok]
    exact get x
  intro x
  obtain ⟨u,s,h,f,g,l⟩ := sm x
  exact ⟨u,_,h,test_low h f g t,l⟩

theorem uniform {q : Word → Code} (t : Ordering)
    (fast : Fast (fun w => (test (q w) t).oracle)) (size : Sized id q) :
    TapeSpace.InPSPACE (fun w => order (q w).run = t) := by
  obtain ⟨s⟩ := serve t fast.poly fast.ok size
  simpa only [decide_eq_true_eq] using s.space

end Bloom.Search.RealSpace.Radical.Bits.Machine

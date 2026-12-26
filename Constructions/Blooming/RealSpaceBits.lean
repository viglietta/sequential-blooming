import Blooming.RealSpaceIteration

namespace Bloom.Search.RealSpace.Budget
open Radical.Bits Complexity Bridge

def work (l : Nat) := storage (bits l) (depth l)

theorem work_poly : PolynomialBound work := by
  have c := PolynomialBound.constant
  have a : PolynomialBound bits :=
    ((c 6).mul PolynomialBound.identity).add (c 10)
  have b := (c 2).mul depth_poly
  exact (((b.add (c 4)).mul (((c 4).mul ((a.add (b.add (c 3))).add (c 2))).add
    (c 6))).add (c 1))

theorem depth_mono {n l : Nat} (e : n ≤ l) : depth n ≤ depth l := by
  have u : rows n ≤ rows l :=
    width_mono (width_mono (width_mono (by omega)))
  have h : height n ≤ height l := by unfold height inputHeight;omega
  have a := Nat.succ_le_succ e
  exact Nat.mul_le_mul (Nat.succ_le_succ h)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul a a)
      (Nat.mul_le_mul_left _ a)) _)

def askBit (l : Nat) (c : Radical.Code) (t : Ordering) :=
  (waitFor (update (bits l) (depth l) c t) (2^(work l+1))
    (Radical.Bits.initial (bits l) (depth l))).getD false

def askOrder (l : Nat) (c : Radical.Code) : Ordering :=
  if askBit l c .lt then .lt else if askBit l c .eq then .eq else .gt

variable {n : Nat}
theorem n_le (d : Target.Drawing n) : n ≤ d.word.length :=
  (Binary.drawing_header d).1.trans (Binary.drawing_header d).2

theorem sign_trace (d : Target.Drawing n) {c : Radical.Code}
    (h : c.depth ≤ depth n)
    (use : ∃ s : List ℚ, (∀ q ∈ s, Literal d.packet q) ∧ c.Uses s) (t : Ordering) :
    Cycle.Trace (update (bits d.word.length) (depth d.word.length) c t) (work d.word.length)
      (Radical.Bits.initial (bits d.word.length) (depth d.word.length))
      (decide (Budget.order c.run = t)) := by
  obtain ⟨s,hs,hc⟩ := use
  exact code_trace (by unfold bits;omega)
    (fun q hq => literal_width d (hs q hq)) hc (h.trans (depth_mono (n_le d))) t

theorem ask_exact (d : Target.Drawing n) : smallOnly d.packet (askOrder d.word.length) := by
  intro c h use
  have a (t : Ordering) :
      askBit d.word.length c t = decide (Budget.order c.run = t) := by
    rw [askBit,run_trace (sign_trace d h use t)]
    rfl
  unfold askOrder
  rw [a,a]
  cases Budget.order c.run <;> rfl

def contact (l : Nat) (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :=
  run (evalWith (askOrder l)) r m s i

theorem contact_eq (d : Target.Drawing n) (m : Mode) (s : Pose n) (i : Fin n) :
    contact d.word.length d.packet m s i = exactSolve d.packet m s i :=
  sufficient (small_exact (ask_exact d)) m s i

theorem contact_strict (d : Target.Drawing n) (s : Pose n) (i : Fin n) :
    contact d.word.length d.packet .strict s i = false ↔ d.solid.motion.Strict s i :=
  strict (ask_exact d) d.correct s i

theorem contact_weak (d : Target.Drawing n) (s : Pose n) (i : Fin n) :
    contact d.word.length d.packet .weak s i = false ↔ d.solid.motion.Weak s i :=
  weak (ask_exact d) d.correct s i

end Bloom.Search.RealSpace.Budget

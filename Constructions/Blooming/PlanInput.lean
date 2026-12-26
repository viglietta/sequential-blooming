import Blooming.PlanRoute
import Blooming.FeasibleSpace

namespace Bloom.Plan
open Spatial Search Target
open Complexity Bridge ConvexUnfolding.SectionE.RegisteredPairMaps
noncomputable section
variable {n : Nat}

def pause {m : Nat} {A : Type} [DecidableEq A] (t : Logic.Test m A) (i : A) : ℚ :=
  (Spare.weight t i : ℚ) / (6 * Logic.M t / 5 + Logic.K t)

theorem pause_value {m : Nat} {A : Type} [DecidableEq A] (t : Logic.Test m A) (i : A) :
    (pause t i : ℝ) = Pause.stop (Logic.M t) (Logic.K t) (Spare.weight t i) := by
  simp [pause,Pause.stop,Pause.B]

def label (j : Fin n) (z : ℚ) (ls : List (Fin n)) : Word :=
  natural j.val ++ scalar z ++ natural ls.length ++ ls.flatMap (fun i => natural i.val)

structure Supplied (n : Nat) where
  drawing : Drawing n
  index : Fin n
  stop : ℚ
  whenPaused : Time
  exactValue : whenPaused.val = stop
  interior : 0 < whenPaused.val ∧ whenPaused.val < 1
  sequence : List (Fin n)
  strict : Runs drawing.solid index whenPaused (time.rest (folded _)) (time.rest (flat _)) sequence

def Supplied.word (d : Supplied n) :=
  pairWords d.drawing.word (label d.index d.stop d.sequence)

theorem Supplied.size (d : Supplied n) : d.sequence.length = n+1 :=
  (Solid.one_pause d.interior d.strict.paused).2

def Supplied.optimal (d : Supplied n) :=
  ∀ l, d.drawing.solid.Segments (time.rest (folded _)) (time.rest (flat _)) l →
    d.sequence.length ≤ l

def Member (mode : Mode) : Prop :=
  ∃ L : Language, TapeSpace.InPSPACE L ∧
    ∀ {j}, ∀ d : Supplied j, L d.word ↔ Wins d.drawing mode

def Hard (mode : Mode) : Prop :=
  ∀ L : Language, TapeSpace.InPSPACE L →
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ j, ∃ d : Supplied j,
      d.word = f w ∧ d.optimal ∧ (L w ↔ Wins d.drawing mode)

def Goal : Prop := ∀ mode, Member mode ∧ Hard mode

theorem larger {u : Word → Word} {a b : Nat} {s : Word} {y : Bool}
    (r : Cycle.Trace u a s y) (h : a ≤ b) : Cycle.Trace u b s y := by
  induction r with
  | finish sm e => exact .finish (le_trans sm h) e
  | next sm e _ ih => exact .next (le_trans sm h) e ih

theorem forget {L : Language} (h : TapeSpace.InPSPACE L) :
    TapeSpace.InPSPACE (fun w => L (firstWord w)) := by
  obtain ⟨p⟩ := Binary.Alternatives.exists_routine h
  have e : (fun w => L (firstWord w)) = fun w => p.answer (firstWord w) = true :=
    funext fun w => propext (p.spec _).symm
  rw [e]
  apply Cycle.space (p.init_time.comp firstWord_polyTime) p.step_time
    (PolynomialBound.power p.c p.k)
  intro w
  have len := projections_length w
  exact larger (p.trace _) (powerBound_mono p.c p.k (by omega))

theorem member {mode : Mode} (h : Target.Member mode) : Member mode := by
  obtain ⟨L,p,a⟩ := h
  refine ⟨_,forget p,fun {j} d => ?_⟩
  simpa only [Supplied.word,firstWord_pair] using a d.drawing

end
end Bloom.Plan

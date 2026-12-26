import Blooming.ReadingApproach
import Blooming.Reduction
import Bloom.PatternSwitch

namespace Bloom.Reading
noncomputable section
open Logic Trace Pattern
variable {m : ℕ} {A : Type} [DecidableEq A]
variable (t : Test m A) (r : Rates)

abbrev Positions (t : Test m A) := Pose (N t + 16)
abbrev Setting (t : Test m A) (x : Positions t) := (view t x).flag
abbrev register (t : Test m A) (x : Positions t) := (view t x).bits

structure Evidence (legal : Positions t → Fin (N t+16) → Prop)
    (q : Positions t → ℝ) : Prop where
  rows : ∀ {x y}, Motion.Arc legal x y → Permitted (Setting t x) (Setting t y)
  high : ∀ {x y}, Motion.Arc legal x y → admissible (Setting t x) = true →
    Setting t x .P = false → Setting t x .C = false →
    Opens (Setting t x) (Setting t y) .B → Setting t x .V = false
  barrier : ∀ {x y}, Motion.Arc legal x y → Prep (Setting t x) →
    ¬ Opens (Setting t x) (Setting t y) .V
  approach : ∀ {x y}, Motion.Arc legal x y → Prep (Setting t x) →
    StartTest (Setting t x) (Setting t y) →
    Setting t x .Q = true ∧ Setting t x .guard = true ∧
      Nonempty (Approach t r (register t x))
  overrun : ∀ {x y}, Motion.Arc legal x y → Prep (Setting t x) →
    Setting t x .Q = true → Setting t x .guard = true → Entry t (register t x) →
    (Opens (Setting t x) (Setting t y) .P ∨
      (Opens (Setting t x) (Setting t y) .C ∧ Setting t x .R = true)) →
    Nonempty (Crossing t r (register t x))
  arrive : ∀ {x y}, Motion.Arc legal x y → Prep (Setting t x) → Compute (Setting t y) →
    Opens (Setting t x) (Setting t y) .C →
    ∃ g, Tip t r (upper t (register t y)) (q y) g
  locks : ∀ {x y}, Motion.Arc legal x y → Compute (Setting t x) → q x < 0 →
    Ordinary t (register t x) → Setting t y .Q = true ∧ Setting t y .guard = true
  release : ∀ {x y}, Motion.Arc legal x y → Compute (Setting t x) → q x < 0 →
    Ordinary t (register t x) → Release (Setting t x) (Setting t y) →
    Nonempty (Crossing t r (register t x))
  tracking : ∀ {x y}, Motion.Arc legal x y → Compute (Setting t x) → q x < 0 →
    Ordinary t (register t x) → Compute (Setting t y) → Nonempty (Track t r (q x) (q y))
  reading : ∀ {x y}, Motion.Arc legal x y → Compute (Setting t x) → q x < 0 →
    Ordinary t (register t x) → Compute (Setting t y) →
    Change (register t x) (register t y) →
    Nonempty (Observation t r .ordinary (register t y) (q y))

variable {t r} {legal : Positions t → Fin (N t+16) → Prop} {q : Positions t → ℝ}

theorem Evidence.rules (h : Bounds t) (e : Evidence t r legal q) :
    Rules (Motion.Arc legal) (view t) (fun x => q x < 0)
      (Entry t) (Exit t) (Ordinary t) Change := by
  refine ⟨e.rows,Pattern.bits t,e.high,e.barrier,?_,?_,?_,e.locks,?_,?_,?_⟩
  · intro x y arc prep start
    obtain ⟨a,b,⟨d⟩⟩ := e.approach arc prep start
    exact ⟨a,b,d.decode h⟩
  · intro x y arc prep a b en op
    obtain ⟨d⟩ := e.overrun arc prep a b en op
    exact d.decode h (entry_ordinary en)
  · intro x y arc prep compute op en
    obtain ⟨g,d⟩ := e.arrive arc prep compute op
    apply d.negative h
    rcases Pattern.bits t arc with same|⟨same,_⟩
    · rw [register,←same]
      exact entry_ordinary en
    · have no := op.1
      rw [same,op.2] at no
      contradiction
  · intro x y arc active neg ok rel
    obtain ⟨d⟩ := e.release arc active neg ok rel
    exact d.decode h ok
  · intro x y arc active neg ok comp
    obtain ⟨d⟩ := e.tracking arc active neg ok comp
    exact d.propagate neg
  · intro x y arc active neg ok comp move
    obtain ⟨d⟩ := e.tracking arc active neg ok comp
    obtain ⟨f⟩ := e.reading arc active neg ok comp move
    exact f.decode h (.inr rfl) (d.propagate neg)

def barriers {T M V : Type} {d : Motion (N t + 16) T M V} (h : Bounds t)
    (e : Evidence t r d.Weak q) : Barriers t d :=
  ⟨view t,fun x => q x < 0,fun _ => rfl,fun _ => rfl,e.rules h⟩

end
end Bloom.Reading

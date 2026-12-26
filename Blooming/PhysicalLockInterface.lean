import Blooming.PhysicalLockRead
import Blooming.PhysicalLockPins

namespace Bloom.PhysicalLock
noncomputable section
open Spatial Logic MachineGraph Reading Trace
variable {m : Nat} {A : Type} [DecidableEq A]
  {t : Test m A} {d : Solid (N t+16)} {r : Rates} {q : Positions t → ℝ} {s c : ℝ}

structure Probes (t : Test m A) (d : Solid (N t+16)) (r : Rates)
    (q : Positions t → ℝ) : Prop where
  start : ∀ x i, let y := Bloom.toggle x i
    Permitted (Setting t x) (Setting t y) → Prep (Setting t x) → StartTest (Setting t x) (Setting t y) →
    Setting t x .Q = true → Setting t x .guard = true →
    Nonempty (Start d x i t r (register t x))
  overrun : ∀ x i, let y := Bloom.toggle x i
    Permitted (Setting t x) (Setting t y) → Prep (Setting t x) →
    Setting t x .Q = true → Setting t x .guard = true → Entry t (register t x) →
    (Opens (Setting t x) (Setting t y) .P ∨
      (Opens (Setting t x) (Setting t y) .C ∧ Setting t x .R = true)) →
    Nonempty (ExitProbe d x i t r (register t x))
  arrive : ∀ y, Compute (Setting t y) → ∃ g, Tip t r (upper t (register t y)) (q y) g
  release : ∀ x i, let y := Bloom.toggle x i
    Permitted (Setting t x) (Setting t y) → Compute (Setting t x) → q x < 0 →
    Ordinary t (register t x) → Release (Setting t x) (Setting t y) →
    Nonempty (ExitProbe d x i t r (register t x))
  move : ∀ x i, let y := Bloom.toggle x i
    Permitted (Setting t x) (Setting t y) → Compute (Setting t x) → q x < 0 →
    Ordinary t (register t x) → Compute (Setting t y) → Nonempty (Move d x i t r (q x) (q y))
  stop : ∀ x i, let y := Bloom.toggle x i
    Permitted (Setting t x) (Setting t y) → Compute (Setting t x) → q x < 0 →
    Ordinary t (register t x) → Compute (Setting t y) →
    Change (register t x) (register t y) →
    Nonempty (Stop d x i t r .ordinary (register t y) (q y))

theorem evidence (input : d.Input) (tiny : Scale.Small (scaleBudget t:ℝ) c s)
    (tests : PhysicalTest.Decoded t d) (p : Pins s t d) (g : Probes t d r q) :
    Evidence t r d.motion.Weak q := by
  refine ⟨tests.rows,tests.high,tests.barrier,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y arc prep op
    have Q := tests.approachQ arc prep op
    have G := p.guard tiny input arc prep Q op
    have step := tests.rows arc
    obtain ⟨i,rfl,weak⟩ := arc
    obtain ⟨a⟩ := g.start x i step prep op Q G
    exact ⟨Q,G,⟨a.approach input weak⟩⟩
  · intro x y arc prep Q G en op
    have step := tests.rows arc
    obtain ⟨i,rfl,weak⟩ := arc
    obtain ⟨a⟩ := g.overrun x i step prep Q G en op
    exact ⟨a.crossing input weak⟩
  · exact fun _ _ active _ => g.arrive _ active
  · exact fun arc active _ _ => p.locks tiny input arc active
  · intro x y arc work neg ord op
    have step := tests.rows arc
    obtain ⟨i,rfl,weak⟩ := arc
    obtain ⟨a⟩ := g.release x i step work neg ord op
    exact ⟨a.crossing input weak⟩
  · intro x y arc work neg ord comp
    have step := tests.rows arc
    obtain ⟨i,rfl,weak⟩ := arc
    obtain ⟨a⟩ := g.move x i step work neg ord comp
    exact ⟨a.track input weak⟩
  · intro x y arc work neg ord comp change
    have step := tests.rows arc
    obtain ⟨i,rfl,weak⟩ := arc
    obtain ⟨a⟩ := g.stop x i step work neg ord comp change
    exact ⟨a.observation input weak⟩

end
end Bloom.PhysicalLock

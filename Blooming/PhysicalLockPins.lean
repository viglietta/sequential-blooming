import Blooming.PhysicalLockKick

namespace Bloom.PhysicalLock
noncomputable section
open Spatial Scale Logic MachineGraph Reading Trace
variable {m : Nat} {A : Type} [DecidableEq A]
  {t : Test m A} {d : Solid (N t+16)} {x y : Positions t} {s c : ℝ}

structure Pins (s : ℝ) (t : Test m A) (d : Solid (N t+16)) : Prop where
  folded : ∀ x i, Prep (Setting t x) → Setting t x .Q = true →
    Setting t x .guard = false → StartTest (Setting t x) (Setting t (Bloom.toggle x i)) →
    Guard s t (register t x) d x i
  closing : ∀ x, Compute (Setting t x) →
    Guard s t (register t x) d x (Pattern.flag t .guard)
  turn : ∀ x, Compute (Setting t x) →
    ∃ (f : Frame d x (Pattern.flag t .Q)) (w : Time),
      |f.gap time.start - eps s * (ideal t .ordinary (register t x)).left| ≤ kappa s ∧
      f.Adequate w s ∧ Lower d (time.sweep x (Pattern.flag t .Q) w) (f.gap w)

theorem hinge {j : Flag} (arc : Motion.Arc d.motion.Weak x y)
    (change : Setting t x j ≠ Setting t y j) : d.motion.Weak x (Pattern.flag t j) := by
  obtain ⟨i,rfl,safe⟩ := arc
  by_cases h : Pattern.flag t j = i
  · exact h.symm ▸ safe
  · exact False.elim (change (by simp only [Setting,Pattern.read_flag,Bloom.toggle,ite_eq_right h]))

theorem Pins.guard (p : Pins s t d) (tiny : Small (scaleBudget t:ℝ) c s)
    (input : d.Input) (arc : Motion.Arc d.motion.Weak x y) (prep : Prep (Setting t x))
    (Q : Setting t x .Q = true) (op : StartTest (Setting t x) (Setting t y)) :
    Setting t x .guard = true := by
  obtain ⟨i,rfl,weak⟩ := arc
  cases h : Setting t x .guard with
  | true => rfl
  | false => exact False.elim ((p.folded x i prep Q h op).blocks tiny input weak)

theorem Pins.locks (p : Pins s t d) (tiny : Small (scaleBudget t:ℝ) c s)
    (input : d.Input) (arc : Motion.Arc d.motion.Weak x y)
    (active : Compute (Setting t x)) : Setting t y .Q = true ∧ Setting t y .guard = true := by
  obtain ⟨Q,G⟩ := active.2.2.2.2
  constructor
  · by_contra bad
    have h := hinge arc (j:=.Q) (fun e => bad (e.symm.trans Q))
    obtain ⟨f,w,a,b,cov⟩ := p.turn x active
    have start : x (Pattern.flag t .Q) = true := Q
    exact f.obstruct _ start a b cov tiny input h
  · by_contra bad
    have h := hinge arc (j:=.guard) (fun e => bad (e.symm.trans G))
    exact (p.closing x active).blocks tiny input h

end
end Bloom.PhysicalLock

import Blooming.AngularSmallSenseCross
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}
open Spatial PhysicalLock
variable {h : Fine c L} {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}
  {mode : Reading.Phase} {q g : ℝ} {w : Bits v}

open Trace Set

structure Track (h : Fine c L) (v : Fixed) (p : Probe) (d : Solid n) (x : Pose n)
    (i : Fin n) (a z : ℝ) where
  f : Curve d x i
  initial : f.q 0 = a
  final : f.q 1 = z
  terms : ℝ → Fin (size v) → ℝ
  tip : ∀ u ∈ Icc (0:ℝ) 1, TipData h v p (terms u) (f.q u) (f.g u)

def Track.move {a z : ℝ} (m : Track h v p d x i a z) :
    Move d x i (register v) (rates h.pos v) a z where
  f := m.f
  U u := (up c v p (m.terms u) + eps (τ c v) * top₀ (register v)) / eps (τ c v)
  initial := m.initial
  final := m.final
  levels u e := (m.tip u e).tip (mul_div_cancel₀ _ (rates h.pos v).positive.ne').symm

structure Samples (h : Fine c L) (v : Fixed) (p : Probe) (d : table v)
    (y : stages v → ℝ) : Prop where
  prepare : ∀ x i, let z := Bloom.toggle x i
    Permitted (flags v x) (flags v z) → Prep (flags v x) → StartTest (flags v x) (flags v z) →
    flags v x .Q = true → flags v x .guard = true →
    Nonempty (Enter h v p d x i (code v x))
  over : ∀ x i, let z := Bloom.toggle x i
    Permitted (flags v x) (flags v z) → Prep (flags v x) →
    flags v x .Q = true → flags v x .guard = true →
    (Opens (flags v x) (flags v z) .P ∨ (Opens (flags v x) (flags v z) .C ∧
      flags v x .R = true)) → Nonempty (Leave h v p d x i (code v x))
  levels : ∀ x, Compute (flags v x) →
    ∃ g, TipData h v p (fractions v (code v x)) (y x) g
  leave : ∀ x i, let z := Bloom.toggle x i
    Permitted (flags v x) (flags v z) → Compute (flags v x) →
    Release (flags v x) (flags v z) → Nonempty (Leave h v p d x i (code v x))
  track : ∀ x i, let z := Bloom.toggle x i
    Permitted (flags v x) (flags v z) → Compute (flags v x) → Compute (flags v z) →
    Nonempty (Track h v p d x i (y x) (y z))
  read : ∀ x i, let z := Bloom.toggle x i
    Permitted (flags v x) (flags v z) → Compute (flags v x) → Compute (flags v z) →
    Change (code v x) (code v z) → Nonempty (Snap h v p d x i .ordinary (code v z) (y z))

variable {d : table v} {y : stages v → ℝ}

theorem Samples.probes (a : Samples h v p d y) (t : Triangle p) :
    Probes (register v) d (rates h.pos v) y := by
  constructor
  · intro x i z e r l b g
    exact (a.prepare x i e r l b g).map (fun u => u.start t)
  · intro x i z e r b g en op
    exact (a.over x i e r b g op).map (fun u => u.exit t (entry_ordinary en))
  · intro x ac
    obtain ⟨g,u⟩ := a.levels x ac
    exact ⟨g,u.decoded t⟩
  · intro x i z e w _ ord op
    exact (a.leave x i e w op).map (fun u => u.exit t ord)
  · intro x i z e w _ _ k
    exact (a.track x i e w k).map Track.move
  · intro x i z e w _ _ k ch
    exact (a.read x i e w k ch).map (fun u => u.stop t)

theorem block (h : Fine c L) (a : d.Input) (t : Triangle p)
    (test : PhysicalTest.Decoded (register v) d)
    (g : Holds h v p d) (b : Samples h v p d y) :
    Reading.Evidence (register v) (rates h.pos v) d.motion.Weak y :=
  PhysicalLock.evidence a (h.tiny v) test (g.pins t) (b.probes t)

end
end Bloom.Angular.Sense

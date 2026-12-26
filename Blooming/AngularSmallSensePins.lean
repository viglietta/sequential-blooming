import Blooming.AngularSmallSenseTurn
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

open Trace
open Reading (Positions Setting)
abbrev stages (v : Fixed) := Positions (register v)
abbrev table (v : Fixed) := Solid (size v+16)
abbrev code (v : Fixed) (x : stages v) := Reading.register (register v) x
abbrev flags (v : Fixed) (x : stages v) := Setting (register v) x
abbrev on (v : Fixed) (j : Flag) := Pattern.flag (register v) j

def closed (_h : Fine c L) (v : Fixed) (p : Probe) (w : Bits v)
    (d : Solid n) (x : Pose n) (i : Fin n) :=
  ∃ D R : ℝ, Low d x i D ∧ 923 ≤ R ∧
    |D - (floorL c v p w - kappa (τ c v) * (R-830))| ≤ L * (cap v * eps (τ c v))

theorem guarded (t : Triangle p) (a : closed h v p w d x i) :
    Guard (τ c v) (register v) w d x i := by
  obtain ⟨D,R,l,u,e⟩ := a
  refine ⟨D,R,l,u,?_⟩
  rw [←ordinary_left c v t w]
  exact e.trans (h.coarse v)

structure Holds (h : Fine c L) (v : Fixed) (p : Probe) (d : table v) : Prop where
  guard : ∀ x i, Prep (flags v x) → flags v x .Q = true →
    flags v x .guard = false → StartTest (flags v x) (flags v (Bloom.toggle x i)) →
    closed h v p (code v x) d x i
  remove : ∀ x, Compute (flags v x) →
    closed h v p (code v x) d x (on v .guard)
  turn : ∀ x, Compute (flags v x) →
    ∃ f : Frame d x (on v .Q),
      |f.gap time.start - floorL c v p (code v x)| ≤ L * (cap v * eps (τ c v)) ∧
      slope L f ∧ Lower d (time.sweep x (on v .Q) (instant h v)) (f.gap (instant h v))

theorem Holds.pins {d : table v} (u : Holds h v p d) (t : Triangle p) :
    Pins (τ c v) (register v) d := by
  refine ⟨fun x i a b e f => guarded t (u.guard x i a b e f),
    fun x a => guarded t (u.remove x a),?_⟩
  intro x a
  obtain ⟨f,e,z,w⟩ := u.turn x a
  refine ⟨f,instant h v,?_,z.turn h v,w⟩
  rw [←ordinary_left c v t]
  exact e.trans (h.coarse v)

end
end Bloom.Angular.Sense

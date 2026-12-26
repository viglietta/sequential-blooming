import Blooming.AngularSmallSenseEntry
import Blooming.AngularSmallSenseTip
import Blooming.AngularSmallSenseDrift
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

def floorL (c : ℚ) (v : Fixed) (p : Probe) (w : Bits v) :=
  response c v p (fractions v w) (p .px) (p .py) - lowCap c v

def floorR (c : ℚ) (v : Fixed) (p : Probe) (w : Bits v) :=
  response c v p (fractions v w) (p .rx) (p .ry) - highCap c v

def shifted (c : ℚ) (v : Fixed) (L : ℝ) (mode : Reading.Phase) (a b : ℝ) :=
  if mode = .entry then
    |a - acceleration c v| ≤ L * nu (cap v) (τ c v) ∧
    |b - Forge.velocity c v| ≤ L * (cap v * eps (τ c v))
  else a = 0 ∧ b = 0

theorem shifted_left (h : Fine c L) (w : Bits v) (t : Triangle p) {D a b : ℝ}
    (r : |D - floorL c v p w| ≤ fault c v L) (j : shifted c v L mode a b) :
    |(D - drop a b) - eps (τ c v) * (Reading.ideal (register v) mode w).left| ≤
      eps (τ c v)/100 := by
  have e : 0 < eps (τ c v) := (rates h.pos v).positive
  unfold shifted at j
  split at j
  · subst mode
    have k := entry_drop h v j.1 j.2
    have eq : floorL c v p w - eps (τ c v) * leftDrop (register v) =
        eps (τ c v) * (Reading.ideal (register v) .entry w).left := entry_left c v t w
    rw [← eq,abs_le]
    constructor <;> linarith only [abs_le.mp k,abs_le.mp r,h.tight v,e]
  · have hm : mode ≠ .entry := by assumption
    obtain ⟨rfl,rfl⟩ := j
    have y : Reading.lo (register v) mode = Reading.lo (register v) .ordinary := by
      cases mode <;> first | rfl | contradiction
    have u : (Reading.ideal (register v) mode w).left =
        (Reading.ideal (register v) .ordinary w).left := by simp only [Reading.ideal,y]
    have k : drop 0 0 = 0 := by simp [drop]
    rw [k,sub_zero,u,← ordinary_left c v t w]
    exact r.trans ((h.tight v).trans (by linarith only [e]))

structure Snap (h : Fine c L) (v : Fixed) (p : Probe) (d : Solid n) (x : Pose n)
    (i : Fin n) (mode : Reading.Phase) (w : Bits v) (q : ℝ) where
  g : ℝ
  C : ℝ
  D : ℝ
  R : ℝ
  a : ℝ
  b : ℝ
  tip : TipData h v p (fractions v w) q g
  edge : |C-(rates h.pos v).c₀| ≤ L * nu (cap v) (τ c v)
  l : |D - floorL c v p w| ≤ fault c v L
  r : |R - floorR c v p w| ≤ fault c v L
  pair : shifted c v L mode a b
  first : Low d x i (D - drop a b)
  second : Low d x i R
  top : q < 0 → Top d x i q g C

def Snap.stop (a : Snap h v p d x i mode w q) (t : Triangle p) :
    Stop d x i (register v) (rates h.pos v) mode w q where
  g := a.g
  C := a.C
  left := a.D - drop a.a a.b
  right := a.R
  tip := a.tip.decoded t
  drift := drift h (a.tip.decoded t) a.edge
  left_read := shifted_left h w t a.l a.pair
  right_read := by
    change |a.R - eps (τ c v) * (Reading.ideal (register v) .ordinary w).right| ≤ eps (τ c v)/100
    rw [← ordinary_right c v t w]
    exact a.r.trans ((h.tight v).trans (by
      linarith only [show 0 < eps (τ c v) from (rates h.pos v).positive]))
  L := a.first
  R := a.second
  B := a.top

end
end Bloom.Angular.Sense

import Blooming.AngularSmallSenseArc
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

open Set

structure Enter (h : Fine c L) (v : Fixed) (p : Probe) (d : Solid n) (x : Pose n)
    (i : Fin n) (w : Bits v) where
  f : Curve d x i
  endPoint : Snap h v p d x i .entry w (f.q 1)
  same : endPoint.g = f.g 1
  approach : Arc h v (fun u => f.q 1 - f.q (1-u)) (fun u => f.g (1-u) - f.g 1)
    (travel c v / 100) 850

def Enter.start (a : Enter h v p d x i w) (t : Triangle p) :
    Start d x i (register v) (rates h.pos v) w where
  f := a.f
  start := by
    have g := q_bound (graph v).bounds (a.endPoint.tip.decoded t)
    have r := a.approach.distance (by norm_num) (by norm_num)
    rw [sub_self] at r
    change |a.f.q 1| ≤ travel c v at g
    linarith only [abs_le.mp g,r,h.travel_pos v]
  drift := by
    intro u e _
    have m := a.approach.loss (w:=1-u) (by
      exact ⟨sub_nonneg.mpr e.2,sub_le_self 1 e.1⟩)
    rw [sub_sub_cancel] at m
    change _ - eps (τ c v)/1000 ≤ _
    linarith only [m,h.tight v,show 0 < eps (τ c v) from (rates h.pos v).positive]
  stop := a.endPoint.stop t
  actual := a.same

def mark (c : ℚ) (v : Fixed) := (M (register v):ℝ) * eps (τ c v)

structure Leave (h : Fine c L) (v : Fixed) (p : Probe) (d : Solid n) (x : Pose n)
    (i : Fin n) (w : Bits v) where
  f : Curve d x i
  tip : TipData h v p (fractions v w) (f.q 0) (f.g 0)
  turn :
    let q := fun u => f.q u - f.q 0
    let g := fun u => f.g u - f.g 0
    Arc h v q g (mark c v * 73 / 100000) 850 ⊕ Arc h v q g (mark c v/100) 79

theorem Leave.shift (a : Leave h v p d x i w) :
    0.60 * mark c v ≤ a.f.q 1 - a.f.q 0 ∧
    ∀ u ∈ Icc (0:ℝ) 1, -(2*fault c v L) ≤ a.f.g u - a.f.g 0 := by
  have mp : 0 < mark c v := mul_pos (M_pos v) (rates h.pos v).positive
  rcases a.turn with z|z
  · refine ⟨?_,fun _ e => z.loss e⟩
    have b := z.distance (by norm_num) (by norm_num)
    linarith only [mp,b]
  refine ⟨?_,fun _ e => z.loss e⟩
  linarith only [mp,z.distance (by norm_num) (by norm_num)]

def Leave.exit (a : Leave h v p d x i w) (t : Triangle p) (ord : Ordinary (register v) w) :
    ExitProbe d x i (register v) (rates h.pos v) w where
  f := a.f
  initial := (a.tip.decoded t).negative (graph v).bounds ord
  final := by
    have g := ((a.tip.decoded t).band (graph v).bounds (Reading.work_range (graph v).bounds ord)).1
    change -0.60 * (M (register v):ℝ) * eps (τ c v) < _ at g
    have s := a.shift.1
    unfold mark at s
    linarith only [s,g]
  level := by
    intro u e _
    have g := (a.tip.strong (ordinary_top _ v t w)).1
    let r := rates h.pos v
    have y : fault c v L ≤ r.ε/1000000 := h.tight v
    unfold r at y
    linarith only [(abs_le.mp g).1,a.shift.2 u e,y,(rates h.pos v).positive]

end
end Bloom.Angular.Sense

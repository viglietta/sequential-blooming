import Blooming.PhysicalLockProbe

namespace Bloom.PhysicalLock
noncomputable section
open Spatial Logic Reading Set
variable {m n : Nat} {A : Type} {d : Solid n} {x : Pose n} {i : Fin n}
  {t : Test m A} {r : Rates} {b : State m A} {a z : ℝ} {p : Phase}

structure Curve (d : Solid n) (x : Pose n) (i : Fin n) where
  q : ℝ → ℝ
  g : ℝ → ℝ
  C : ℝ → ℝ
  cq : Continuous q
  cg : Continuous g
  cc : Continuous C
  patches : ∀ u ∈ Icc (0:ℝ) 1, q u < 0 → Top d x i (q u) (g u) (C u)

theorem Curve.safe (f : Curve d x i) (input : d.Input) (h : d.motion.Weak x i) :
    ∀ u ∈ Icc (0:ℝ) 1, f.q u < 0 → f.g u + f.C u * f.q u ≤ 0 :=
  fun u e l => (f.patches u e l).safe input h l

structure Stop (d : Solid n) (x : Pose n) (i : Fin n)
    (t : Test m A) (r : Rates) (p : Phase) (b : State m A) (q : ℝ) where
  g : ℝ
  C : ℝ
  left : ℝ
  right : ℝ
  tip : Tip t r (upper t b) q g
  drift : |(C-r.c₀)*q| ≤ r.ε/1000
  left_read : |left-r.ε*(ideal t p b).left| ≤ r.ε/100
  right_read : |right-r.ε*(ideal t p b).right| ≤ r.ε/100
  L : Low d x i left
  R : Low d x i right
  B : q < 0 → Top d x i q g C

def Stop.observation (f : Stop d x i t r p b a) (input : d.Input) (h : d.motion.Weak x i) :
    Observation t r p b a :=
  ⟨f.g,f.C,f.left,f.right,f.tip,f.drift,f.left_read,f.right_read,
    f.L.safe input h,f.R.safe input h,fun l => (f.B l).safe input h l⟩

structure Start (d : Solid n) (x : Pose n) (i : Fin n)
    (t : Test m A) (r : Rates) (b : State m A) where
  f : Curve d x i
  start : f.q 0 < 0
  drift : ∀ u ∈ Icc (0:ℝ) 1, f.q u = 0 → f.g 1-r.ε/1000 ≤ f.g u
  stop : Stop d x i t r .entry b (f.q 1)
  actual : stop.g = f.g 1

def Start.approach (p : Start d x i t r b) (input : d.Input) (h : d.motion.Weak x i) :
    Approach t r b :=
  ⟨p.f.q,p.f.g,p.f.C,p.f.cq,p.f.cg,p.f.cc,p.start,p.f.safe input h,p.drift,
    p.stop.observation input h,p.actual⟩

structure Move (d : Solid n) (x : Pose n) (i : Fin n)
    (t : Test m A) (r : Rates) (a z : ℝ) where
  f : Curve d x i
  U : ℝ → ℝ
  initial : f.q 0 = a
  final : f.q 1 = z
  levels : ∀ u ∈ Icc (0:ℝ) 1, Tip t r (U u) (f.q u) (f.g u)

def Move.track (p : Move d x i t r a z) (input : d.Input) (h : d.motion.Weak x i) :
    Track t r a z :=
  ⟨p.f.q,p.f.g,p.f.C,p.U,p.f.cq,p.f.cg,p.f.cc,p.initial,p.final,p.levels,p.f.safe input h⟩

structure ExitProbe (d : Solid n) (x : Pose n) (i : Fin n)
    (t : Test m A) (r : Rates) (b : State m A) where
  f : Curve d x i
  initial : f.q 0 < 0
  final : 0 ≤ f.q 1
  level : ∀ u ∈ Icc (0:ℝ) 1, f.q u = 0 →
    r.kd*(r.ε*(upper t b-exitMark t))-r.ε/1000 ≤ f.g u

def ExitProbe.crossing (p : ExitProbe d x i t r b) (input : d.Input) (h : d.motion.Weak x i) :
    Crossing t r b :=
  ⟨p.f.q,p.f.g,p.f.C,p.f.cq,p.f.cg,p.f.cc,p.initial,p.final,p.level,p.f.safe input h⟩

end
end Bloom.PhysicalLock

import Blooming.ReadingTip

namespace Bloom.Reading
noncomputable section
open Logic Set
variable {m : ℕ} {A : Type} (t : Test m A) (r : Rates)

structure Observation (p : Phase) (b : State m A) (q : ℝ) where
  g : ℝ
  C : ℝ
  left : ℝ
  right : ℝ
  tip : Tip t r (upper t b) q g
  drift : |(C-r.c₀)*q| ≤ r.ε/1000
  left_read : |left-r.ε*(ideal t p b).left| ≤ r.ε/100
  right_read : |right-r.ε*(ideal t p b).right| ≤ r.ε/100
  left_clear : 0 ≤ left
  right_clear : 0 ≤ right
  sec_clear : q < 0 → g+C*q ≤ 0

structure Track (start finish : ℝ) where
  q : ℝ → ℝ
  g : ℝ → ℝ
  C : ℝ → ℝ
  U : ℝ → ℝ
  cq : Continuous q
  cg : Continuous g
  cc : Continuous C
  initial : q 0 = start
  final : q 1 = finish
  levels : ∀ s ∈ Icc (0:ℝ) 1, Tip t r (U s) (q s) (g s)
  safe : ∀ s ∈ Icc (0:ℝ) 1, q s < 0 → g s + C s*q s ≤ 0

structure Crossing (b : State m A) where
  q : ℝ → ℝ
  g : ℝ → ℝ
  C : ℝ → ℝ
  cq : Continuous q
  cg : Continuous g
  cc : Continuous C
  initial : q 0 < 0
  final : 0 ≤ q 1
  level : ∀ s ∈ Icc (0:ℝ) 1, q s = 0 →
    r.kd*(r.ε*(upper t b-exitMark t))-r.ε/1000 ≤ g s
  safe : ∀ s ∈ Icc (0:ℝ) 1, q s < 0 → g s + C s*q s ≤ 0

variable {t r} {b : State m A} {a z : ℝ}

theorem Observation.decode {p : Phase} (s : Observation t r p b a)
    (h : Bounds t) (stage : p = .entry ∨ p = .ordinary) (neg : a < 0) :
    Accepted t p b := by
  let y : Gaps := ⟨s.left,s.right,-(s.g+s.C*a)⟩
  have top : Reads (ideal t p b).top y.top := by
    have eq : (ideal t p b).top = (ideal t .ordinary b).top := by
      rcases stage with rfl | rfl <;> rfl
    rw [eq]
    exact s.tip.sense s.drift
  have u : (ideal t p b).tracks y :=
    ⟨⟨r.ε,r.positive,s.left_read⟩,⟨r.ε,r.positive,s.right_read⟩,top⟩
  exact (test h u).1.mp ⟨s.left_clear,s.right_clear,neg_nonneg.mpr (s.sec_clear neg)⟩

theorem Track.propagate (d : Track t r a z) (old : a < 0) : z < 0 := by
  have ok := no_bypass d.cq d.cg d.cc d.levels d.safe (by rwa [d.initial])
  rw [←d.final]
  exact ok 1 (by simp)

theorem Crossing.decode (d : Crossing t r b) (h : Bounds t) (ok : Ordinary t b) :
    Exit t b := by
  apply exit_upper h ok (g:=-(r.kd*(r.ε*(upper t b-exitMark t))-r.ε/1000))
  · apply exit_sense r
    rw [abs_le]
    constructor <;> linarith [r.positive]
  · apply le_of_not_gt
    intro bad
    have at_zero (s : ℝ) (p : s ∈ Icc (0:ℝ) 1) (e : d.q s = 0) :
        0 < d.g s + d.C s*d.q s := by
      rw [e,mul_zero,add_zero]
      linarith [d.level s p e]
    obtain ⟨s,p,q,g⟩ := Stop.penetration isPreconnected_Icc d.cq
      (d.cg.add (d.cc.mul d.cq)) at_zero (by simp) (by simp) d.initial d.final
    exact g.not_ge (d.safe s p q)

end
end Bloom.Reading

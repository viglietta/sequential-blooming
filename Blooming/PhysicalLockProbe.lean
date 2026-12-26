import Blooming.PhysicalLockSection

namespace Bloom.PhysicalLock
noncomputable section
open Spatial
variable {n : Nat} {d : Solid n} {s : Fin n → Time} {x : Pose n} {i : Fin n}
    {q g C D : ℝ}

def Lower (d : Solid n) (s : Fin n → Time) (D : ℝ) :=
  ∃ r : Ray d s, r.q r.x = D ∧ 0 < r.q r.y ∧
    (r.q r.x < 0 → r.Covered ∧ 0 < r.triangle.g r.point)

def Upper (d : Solid n) (s : Fin n → Time) (q g C : ℝ) :=
  ∃ r : Ray d s, r.q r.x = q ∧ r.g r.x = g ∧ r.C = C ∧ 0 < r.q r.y ∧
    (r.q r.x < 0 → r.Covered)

theorem Lower.clear (a : Lower d s D) (input : d.Input) (h : d.motion.Clear s) :
    0 ≤ D := by
  obtain ⟨r,rfl,u,p⟩ := a
  exact r.lower input h u p

theorem Upper.clear (a : Upper d s q g C) (input : d.Input) (h : d.motion.Clear s)
    (neg : q < 0) : g + C*q ≤ 0 := by
  obtain ⟨r,rfl,rfl,rfl,u,p⟩ := a
  exact r.upper input h neg u (p neg)

def Low (d : Solid n) (x : Pose n) (i : Fin n) (D : ℝ) :=
  ∃ w : Time, Lower d (time.sweep x i w) D

def Top (d : Solid n) (x : Pose n) (i : Fin n) (q g C : ℝ) :=
  ∃ w : Time, Upper d (time.sweep x i w) q g C

theorem Low.safe (a : Low d x i D) (input : d.Input) (h : d.motion.Weak x i) :
    0 ≤ D := by
  obtain ⟨w,p⟩ := a
  exact p.clear input (h w)

theorem Top.safe (a : Top d x i q g C) (input : d.Input) (h : d.motion.Weak x i) :
    q < 0 → g + C*q ≤ 0 := by
  obtain ⟨w,p⟩ := a
  exact p.clear input (h w)

end
end Bloom.PhysicalLock

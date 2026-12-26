import Blooming.PhysicalTestTransfer

namespace Bloom.PhysicalTest
noncomputable section
open Spatial

variable {n : Nat} {d : Solid n} {s : Fin n → Time} {a : Fin (n+1)}
    {x : R3} {ε : ℝ}

def defect (d : Solid n) (s : Fin n → Time) (a i : Fin (n+1)) (p : V) :=
  dot (normal d s a i) (p - d.world s a 0) - d.offset i

theorem defect_world (d : Solid n) (s : Fin n → Time) (a i : Fin (n+1)) (p : V) :
    defect d s a i (d.world s a p) = dot (d.plane i) p - d.offset i := by
  rw [defect,evaluate,show ∀ u : V, dot u 0 = 0 from by intro u;simp [dot],sub_zero]

theorem sample_iff : Sample d s a x ↔
    defect d s a a (vec x) = 0 ∧ ∀ i, defect d s a i (vec x) ≤ 0 := by
  constructor
  · rintro ⟨p,⟨h,l⟩,e⟩
    rw [← e,defect_world,l,sub_self]
    exact ⟨rfl,fun i => by rw [defect_world];exact sub_nonpos.mpr (h i)⟩
  · obtain ⟨p,e⟩ := d.onto s a (vec x)
    rw [← e,defect_world]
    rintro ⟨h,l⟩
    refine ⟨p,⟨?_,sub_eq_zero.mp h⟩,e⟩
    intro i
    have q := l i
    rw [defect_world] at q
    exact sub_nonpos.mp q

def Close (d : Solid n) (s : Fin n → Time) (a : Fin (n+1)) (ε : ℝ) (x : R3) :=
  ∃ p : R3, Sample d s a p ∧ dist (vec p) (vec x) < ε

theorem perturb {p : V} (e : dist p (vec x) < ε)
    (plane : defect d s a a p = 0) (sides : ∀ i, defect d s a i p ≤ 0) :
    Close d s a ε x :=
  ⟨⟨p.1,p.2.1,p.2.2⟩,sample_iff.mpr ⟨plane,sides⟩,e⟩

private theorem project_bound {v : V} (u : dot v v = 1) {c : ℝ} (h : |c| < ε)
    (p : V) : dist (p-c • v) p < ε := by
  have b (y z w : ℝ) (eq : y*y + z*z + w*w = 1) (x : ℝ) :
      dist (x-c*y) x < ε := by
    have l : |y| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg z,sq_nonneg w]
    rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg c) l) h
  unfold dot at u
  refine max_lt (b v.1 v.2.1 v.2.2 u p.1) (max_lt ?_ ?_)
  · exact b v.2.1 v.1 v.2.2 (by linarith) p.2.1
  · exact b v.2.2 v.1 v.2.1 (by linarith) p.2.2

theorem project (e : |defect d s a a (vec x)| < ε)
    (sides : ∀ i, i ≠ a → defect d s a i (vec x) ≤
      defect d s a a (vec x) * dot (normal d s a i) (normal d s a a)) :
    Close d s a ε x := by
  let v := normal d s a a
  let c := defect d s a a (vec x)
  let p := vec x - c • v
  have eq (i : Fin (n+1)) : defect d s a i p =
      defect d s a i (vec x) - c * dot (normal d s a i) v := by
    unfold p defect
    rw [sub_right_comm (vec x),Solid.dot_diff,Corner.mul]
    ring
  have on : defect d s a a p = 0 := by
    rw [eq,show dot (normal d s a a) v = 1 from unit ..,mul_one]
    exact sub_self _
  refine perturb (p:=p) (project_bound (unit ..) e _) on ?_
  intro i
  by_cases m : i = a
  · exact m.symm ▸ on.le
  · rw [eq]
    exact sub_nonpos.mpr (sides i m)

end
end Bloom.PhysicalTest

import Blooming.MeshCertOuter

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Angular.Fan (Axes)

private theorem rise {d r : ℝ} (h : ∀ i, f.D r i < d) {k : Nat} (e : k ≤ n) (p : 0 < k) :
    0 < f.height k r d := by
  induction k with
  | zero => omega
  | succ k ih =>
    let i : Fin n := ⟨k,e⟩
    have step : f.height (k+1) r d = f.height k r d + f.β i*(d-f.D r i) := f.step i
    rw [step]
    refine add_pos_of_nonneg_of_pos ?_ (mul_pos (f.pos i) (sub_pos.mpr (h i)))
    cases k with
    | zero => exact le_rfl
    | succ k => exact (ih (by omega) (by omega)).le

theorem localized (s : f.Small a κ) {x : Point}
    (side : 0 ≤ x.d+a*x.h) (top : x.h ≤ 0) (endPlane : x.h ≤ f.guard κ x.r x.d)
    {j : Nat} (pos : 0 < j) (hj : j ≤ n) (v : f.height j x.r x.d ≤ x.h) : Band x := by
  have z : 0 ≤ x.d := by
    linarith only [side,mul_nonpos_of_nonneg_of_nonpos s.side.le top]
  have lo : 788 < x.r := by
    by_contra! e
    exact (f.front e z j hj pos.ne').not_ge (v.trans top)
  have active : ∃ i, x.d ≤ f.D x.r i := by
    by_contra! h
    exact (rise h hj pos).not_ge (v.trans top)
  obtain ⟨i,hi⟩ := active
  have up : x.r < 831 := by
    by_contra! h
    have y (k : Fin n) : 0 ≤ f.D x.r k ∧ f.D x.r k ≤ x.r := by
      rw [f.line]
      have b := f.inc k
      have m : 0 ≤ x.r-f.start k := by linarith only [h,(f.band k).2]
      refine ⟨mul_nonneg m (by linarith only [b.1]),?_⟩
      linarith only [mul_le_of_le_one_right m (show f.slope k ≤ 1 by linarith only [b.2]),
        (f.band k).1]
    have g (k : Fin n) : |x.d-f.D x.r k| ≤ x.r := by
      rw [abs_le]
      constructor <;> linarith only [z,hi,y i,y k]
    have p : 0 ≤ x.r := by linarith only [h]
    unfold Frame.guard at endPlane
    linarith only [v,endPlane,(abs_le.mp (f.height_bound hj p g)).1,
      (abs_le.mp (f.height_bound le_rfl p g)).2,mul_le_mul_of_nonneg_left s.budget p,
      mul_le_mul_of_nonneg_left h s.pos.le,s.pos]
  have w : x.r ≤ 832 := by linarith only [up]
  have d := hi.trans (f.size lo.le w i).2.le
  have k := (abs_le.mp (f.bound lo.le w hj (show -1 ≤ x.d by linarith only [z]) d)).1
  exact ⟨lo.le,up.le,z,d,by linarith only [k,v,s.one,s.budget],top⟩

theorem inverse (A : Axes) (rank : det A ≠ 0) (y : V) : lift A (chart A y) = y := by
  have e : (chart A y).r • cross A.D A.S + (chart A y).d • cross A.S A.R +
      (chart A y).h • cross A.R A.D = det A • y := by
    ext <;> simp [chart,det,dot,cross] <;> ring
  rw [lift,e,inv_smul_smul₀ rank]

variable {A : Axes}
theorem ban (s : f.Small a κ) (rank : det A ≠ 0) (g : Local A p f a κ)
    (seam : Seam A p) (outside : Fresh A p)
    {y : V} (c : 0 ≤ gap p (Pattern.label .C) y) (q : 0 ≤ gap p (Pattern.label .Q) y)
    (w : 0 ≤ gap p W y) {u : Face n} (h : Outer u) (e : gap p u y = 0)
    (i : Fin n) : 0 < gap p (panel i) y := by
  have a1 := ((g .side y).transfer.1).mp c
  have a2 := ((g (.data 0) y).transfer.1).mp q
  have a3 := ((g .endPlane y).transfer.1).mp w
  apply (g (.data i.succ) y).transfer.2.2.mpr
  apply sub_pos.mpr
  by_contra! v
  have b := localized s (x:=chart A y) a1 (sub_nonneg.mp a2) (sub_nonneg.mp a3)
    (Nat.succ_pos i.val) i.isLt v
  have k : 0 < gap p u (lift A (chart A y)) := by
    by_cases m : u = I
    · subst u; exact seam.clear b rank
    exact outside.interior h m b
  rw [inverse A rank,e] at k
  exact lt_irrefl _ k

end
end Bloom.Plan.MeshCert

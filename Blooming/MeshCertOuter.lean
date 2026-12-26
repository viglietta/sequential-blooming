import Blooming.MeshCertChart
import Blooming.MeshCertPoints

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Angular.Fan (Axes)
variable {A : Axes}

private theorem interval {l u t : ℝ} (n : l ≤ t) (m : t ≤ u)
    (g : ℝ → ℝ) (e : Mesh.IsLine g) (p : ∀ z ∈ [l,u], 0 < g z) : 0 < g t := by
  have a := p l (by simp)
  have b := p u (by simp)
  rcases (n.trans m).eq_or_lt with h|h
  · rw [show t=l by linarith];exact a
  let w := (t-l)/(u-l)
  have z : 0 ≤ w := div_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr h.le)
  have r : w ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (by linarith)
  have y := e l u w
  have v : l+w*(u-l) = t := by
    unfold w
    rw [div_mul_cancel₀ _ (sub_pos.mpr h).ne',add_sub_cancel]
  rw [v] at y
  rcases z.eq_or_lt with q|q
  · rw [←q,zero_mul,add_zero] at y;exact y.symm ▸ a
  linarith only [y,mul_pos q b,mul_nonneg (sub_nonneg.mpr r) a.le]

theorem Fresh.interior (e : Fresh A p) {u : Face n} (r : Outer u) (d : u ≠ I)
    {x : Point} (b : Band x) : 0 < gap p u (lift A x) := by
  obtain ⟨l,h,w,q,m,z⟩ := b
  let g (i j k : ℝ) := gap p u (lift A ⟨i,j,k⟩)
  have e1 (i j k : ℝ) :
      g i j k = (p.offset u : ℝ) - (det A)⁻¹ *
        (i * dot (real (p.normal u)) (cross A.D A.S) +
         j * dot (real (p.normal u)) (cross A.S A.R) +
         k * dot (real (p.normal u)) (cross A.R A.D)) := by
    simp only [g,gap,lift,dot_right,dot_plus]
  refine interval l h (fun i => g i x.d x.h) ?_ (fun i hi => ?_)
  · intro i j t; simp only [e1];ring
  refine interval w q (fun j => g i j x.h) ?_ (fun j hj => ?_)
  · intro v j t; simp only [e1];ring
  refine interval m z (g i j) ?_ (e u r d i hi j hj)
  intro v x t; simp only [e1];ring

theorem Seam.clear (seam : Seam A p) {x : Point} (b : Band x) (ind : det A ≠ 0) :
    0 < gap p I (lift A x) := by
  obtain ⟨k,t,h,l,e⟩ := seam
  have u := e (lift A x)
  rw [fromChart _ ind] at u
  refine u.transfer.2.2.mpr (add_pos_of_nonneg_of_pos ?_ (mul_pos h ?_))
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos l b.2.2.2.2.2).trans b.2.2.1)
  · linarith only [b.1]

theorem moving (s : f.Small a κ) (rank : det A ≠ 0) (g : Local A p f a κ)
    (seam : Seam A p) (outside : Fresh A p) (x : New n) :
    ExistsAt p x.triple := by
  refine ⟨lift A (x.place f a κ),fun u => ?_⟩
  by_cases h : ∃ k, name k = u
  · obtain ⟨k,rfl⟩ := h
    have e := g k (lift A (x.place f a κ))
    rw [fromChart _ rank] at e
    obtain ⟨t,r⟩ := place_ok s x k
    exact ⟨e.transfer.1.mpr t,e.transfer.2.1.trans r⟩
  have z : 0 < gap p u (lift A (x.place f a κ)) := by
    by_cases y : u = I
    · subst u;exact seam.clear (band s x) rank
    exact outside.interior (fun k e => h ⟨k,e⟩) y (band s x)
  exact ⟨z.le,iff_of_false z.ne' (fun m => h (x.local_only m))⟩

end
end Bloom.Plan.MeshCert

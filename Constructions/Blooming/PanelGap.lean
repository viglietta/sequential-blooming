import Blooming.PanelChart

namespace Bloom.Spatial.Panel
open Fan
noncomputable section
variable {n : Nat} {d : Solid n} {c : Chart} {i : Fin n}
  {f g : Fin (n+1)} {u v : Sheet} {s : Fin n → Time} {μ : ℝ}

theorem inward {p : V} {xs : List Bend} (non : ∀ b ∈ xs, 0 ≤ b.delta p) :
    Guard.diff p xs ≤ 0 := by
  induction xs with
  | nil => exact le_refl _
  | cons b xs ih =>
    obtain ⟨l,m⟩ := List.forall_mem_cons.mp non
    exact add_nonpos (neg_nonpos.mpr l) (ih m)

theorem flat_only {p q : V} {xs : List Bend}
    (chain : Patch p μ xs u) (m : 0 ≤ μ) (tiny : μ ≤ 1/16)
    (total : variation xs ≤ μ) (left : ∀ a ∈ xs, a.delta p ≤ 0)
    (right : ∀ a ∈ xs, 0 ≤ a.delta q) (hit : run p xs = q) :
    p = q ∧ ∀ a ∈ xs, a.delta p = 0 := by
  obtain ⟨x,y,z,r⟩ := uniform chain tiny m total
  have h := hpos p xs
  have a := Guard.change (R:=64*μ*H p xs) (by rw [← hit,abs_sub_comm];exact x : |p.1-q.1| ≤ _)
    (by rw [← hit,abs_sub_comm];exact y : |p.2.1-q.2.1| ≤ _) xs
  rw [← Guard.signed left] at a
  have k := inward right
  have l := mul_le_mul_of_nonneg_right total (show 0 ≤ 64*μ*H p xs by positivity)
  have g := mul_le_mul_of_nonneg_right (mul_self_le_mul_self m tiny) h
  have zero : H p xs = 0 := by linarith only [a,k,l,g,h]
  have e : size (run p xs) p ≤ 0 := (within _ _).trans (by simpa [zero] using r)
  rw [hit] at e
  simp only [size,max_le_iff,abs_nonpos_iff,sub_eq_zero] at e
  exact ⟨(Prod.ext e.1 (Prod.ext e.2.1 e.2.2)).symm,Guard.off zero⟩

structure Graph (c : Chart) (d : Solid n) (f : Fin (n+1)) (u : Sheet) : Prop where
  normal : c.read (d.plane f) = u.up
  offset : d.offset f = u.len⁻¹ * u.h

namespace Graph
variable (a : Graph c d f u)
include a
theorem gap (x : V) :
    dot (d.plane f) x - d.offset f = u.len⁻¹ * u.residual (c.read x) := by
  rw [← c.scalar,a.normal,a.offset,Sheet.up,dot_left]
  simp only [dot,Sheet.raw,Sheet.residual,Sheet.atP]
  ring

theorem tight {x : V} : dot (d.plane f) x = d.offset f ↔ u.residual (c.read x) = 0 := by
  have l : 0 < u.len := lt_of_lt_of_le one_pos u.length_ge
  rw [← sub_eq_zero,a.gap,mul_eq_zero,or_iff_right (inv_ne_zero l.ne')]

theorem below {x : V} (h : d.contains x) : u.residual (c.read x) ≤ 0 := by
  have l : 0 < u.len := lt_of_lt_of_le one_pos u.length_ge
  have k := sub_nonpos.mpr (h f)
  rw [a.gap] at k
  exact nonpos_of_mul_nonpos_right k (inv_pos.mpr l)

end Graph

end
end Bloom.Spatial.Panel

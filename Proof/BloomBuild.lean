import BloomSupport

namespace Bloom.Checking.Geometry
open Bloom Spatial
noncomputable section
variable {n : Nat} {a : Scheme n}

namespace Valid
variable (v : Valid a)
include v

theorem plane_positive (f : Fin (n+1)) : 0 < Spatial.sq (toV (a.planes f).1) := by
  refine lt_of_le_of_ne (Spatial.nonneg _) ?_
  intro h
  have z := Spatial.sq_zero h.symm
  obtain ⟨p,all⟩ := v.volume
  obtain ⟨q,t,_⟩ := v.facets f
  have gt := all f
  simp [gap,z,dot] at gt t
  linarith

omit v in
private theorem positive_angle {u w p q : V} (hu : Spatial.sq u = 1) (hw : Spatial.sq w = 1)
    (lu : dot u p < dot u q) (lw : dot w p < dot w q) :
    0 < 1 + dot u w := by
  have eq : Spatial.sq (u+w) = 2 * (1 + dot u w) := by
    simp [Spatial.sq,dot] at hu hw ⊢
    linear_combination hu + hw
  have nz : u+w ≠ 0 := by
    intro z
    rw [eq_neg_of_add_eq_zero_left z] at lu
    simp [dot] at lu lw
    linarith
  have pos := lt_of_le_of_ne (Spatial.nonneg (u+w)) (fun t => nz (Spatial.sq_zero t.symm))
  linarith

theorem assemble : ∃ d : Solid n, Search.Represents a.packet d := by
  let k (f) := (Real.sqrt (Spatial.sq (toV (a.planes f).1)))⁻¹
  have pos (f) : 0 < k f := inv_pos.mpr (Real.sqrt_pos.mpr (v.plane_positive f))
  let plane (f) := k f • toV (a.planes f).1
  let offset (f) := k f * (a.planes f).2
  have unit (f) : Spatial.sq (plane f) = 1 := by
    have scale (u : V) (t : ℝ) : Spatial.sq (t • u) = t^2 * Spatial.sq u := by
      simp [Spatial.sq,dot]; ring
    unfold plane k
    rw [scale,inv_pow,Real.sq_sqrt (v.plane_positive f).le,inv_mul_cancel₀ (v.plane_positive f).ne']
  have change (f) (x) : offset f - dot (plane f) x = k f * gap a f x := by
    simp [plane,offset,gap,dot]; ring
  obtain ⟨z,vol⟩ := v.volume
  have lt (f) : dot (plane f) z < offset f :=
    sub_pos.mp ((change f z).symm ▸ mul_pos (pos f) (vol f))
  have eq (i : Fin n) (f) (hf : gap a f (toV (a.pin i)) = 0) :
      dot (plane f) (toV (a.pin i)) = offset f := by
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [change,hf,mul_zero]
  have child (i) := eq i i.succ (v.hinges i).2.1
  have parent (i) := eq i (a.packet.tree.parent i) (v.hinges i).2.2.1
  let d : Solid n := {
    plane := plane
    offset := offset
    tree := a.packet.tree
    pin := fun i => toV (a.pin i)
    unit := unit
    child := child
    parent := parent
    adjacent := fun i => positive_angle (unit _) (unit _)
      ((lt _).trans_eq (child i).symm) ((lt _).trans_eq (parent i).symm) }
  exact ⟨d,rfl,fun _ => rfl,fun f => ⟨k f,pos f,rfl,rfl⟩⟩

end Valid
end
end Bloom.Checking.Geometry

import Blooming.PhysicalTestFrame

namespace Bloom.PhysicalTest
open Spatial
noncomputable section
variable {n : Nat} {d : Solid n} {s : Fin n → Time} {a b : Fin (n+1)}
    {r : Cert.Row ℝ}

theorem strict_facet (input : d.Input) (p : Placed d s a b r)
    (hit : r.Transverse) (z : V) (atHit : d.world s b z = vec r.hit)
    (onPlane : dot (d.plane b) z = d.offset b) :
    ∀ j, j ≠ b → dot (d.plane j) z < d.offset j := by
  intro j ne
  by_contra bad
  have fence := le_of_not_gt bad
  obtain ⟨y,h⟩ := input.facets b
  let N := vec r.N
  let u := normal d s b j
  let w := d.world s b z - d.world s b y
  have fw : 0 < dot u w := by
    unfold u w; rw [evaluate]
    exact sub_pos.mpr ((h.2 j ne).trans_le fence)
  have eq (x : V) (hx : d.onFace b x) :
      dot N (d.world s b z - d.world s b x) = 0 := by
    have o := row_plane p z
    have v := row_plane p x
    unfold N
    rw [Solid.dot_diff,onPlane,sub_self,mul_zero] at o
    rw [Solid.dot_diff,hx.2,sub_self,mul_zero] at v
    rw [Solid.dot_diff]
    linarith
  have hw : dot N w = 0 := eq y h.1
  let D := fun x : R3 => vec r.hit-vec x
  have aux {x : R3} (t : Sample d s b x) : dot N (D x) = 0 ∧ 0 ≤ dot u (D x) := by
    obtain ⟨v,m,g⟩ := t
    unfold D
    rw [←g,←atHit]
    exact ⟨eq v m,by unfold u;rw [evaluate];exact sub_nonneg.mpr ((m.1 j).trans fence)⟩
  refine no_cycle (f:=fun x => dot u (D x)) (g:=fun x => area N w (D x))
    (a:=r.p) (b:=r.q) (xs:=r.r::r.tail) ?_
  intro e he
  have t : e ∈ r.edges := he
  have m := List.of_mem_zip he
  have l := aux (p.target e.1 m.1)
  have rr : e.2 ∈ r.p::r.q::r.r::r.tail := by
    have q := m.2
    simp at q ⊢
    tauto
  have k := aux (p.target e.2 rr)
  have sign : 0 < area N (D e.1) (D e.2) := by
    rw [←side]
    exact hit.2.2.2.2 e t
  exact ⟨l.2,k.2,ratio l.1 k.1 hw fw sign⟩

theorem collision (input : d.Input) (p : Placed d s a b r) (hit : r.Transverse) :
    ¬ d.motion.Clear s := by
  obtain ⟨x,hx,ex⟩ := p.x
  obtain ⟨y,hy,ey⟩ := p.y
  obtain ⟨t,l,u,h⟩ := hit.2.2.1
  let q := mix x y t
  let z := d.relative s a b q
  have atHit : d.world s b z = vec r.hit := by
    rw [show d.world s b z = d.world s a q from d.common ..,h]
    unfold q
    rw [Solid.world_mix,ex,ey]
    rfl
  have L := (source_plane p x ex) ▸ hit.1
  have R := (source_plane p y ey) ▸ hit.2.1
  have nz : gain d s b r ≠ 0 := by intro e;rw [e,zero_mul] at L;exact (lt_irrefl _ L)
  have eq : dot (d.plane b) z = d.offset b := by
    have m := row_plane p z
    rw [atHit] at m
    exact sub_eq_zero.mp ((mul_eq_zero.mp (m.symm.trans hit.2.2.2.1)).resolve_left nz)
  have strict := strict_facet input p hit z atHit eq
  have ok : d.inside b z := by
    refine ⟨⟨?_,eq⟩,strict⟩
    intro j
    by_cases e : j = b
    · subst j;exact eq.le
    · exact (strict j e).le
  have mem : d.onFace a q := Solid.blend hx hy l.le u.le
  rcases nz.lt_or_gt with a0|a0
  · exact Solid.crossing p.distinct (input.facets _) hx hy
      (neg_of_mul_pos_right L a0.le) (pos_of_mul_neg_right R a0.le) mem ok
  · exact Solid.crossing p.distinct (input.facets _) hy hx
      (neg_of_mul_neg_right R a0.le) (pos_of_mul_pos_right L a0.le) mem ok

end
end Bloom.PhysicalTest

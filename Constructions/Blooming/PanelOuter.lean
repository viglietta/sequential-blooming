import Blooming.PanelEnd

namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

theorem affine_path (d : Solid n) (s : Fin n → Time) (l : List (Fin n)) (w : V) :
    ∃ u : V, ∃ b : ℝ, ∀ x, dot w (d.action.place s l x) = dot u x + b := by
  induction l generalizing w with
  | nil => exact ⟨w,0,fun _ => (add_zero _).symm⟩
  | cons i l ih =>
    let u := w
    let v := Spatial.turn (vector (d.plane (d.tree.parent i)) (d.plane i.succ)) (s i).val u
    obtain ⟨a,b,h⟩ := ih v
    refine ⟨a,b + dot u (d.pin i) - dot v (d.pin i), fun x => ?_⟩
    change dot u ((d.hinge i).act (s i).val (d.action.place s l x)) = _
    rw [Solid.hinge,Hinge.act]
    have e (y : V) :
        dot u (Spatial.turn (vector (d.plane i.succ) (d.plane (d.tree.parent i))) (s i).val y) =
        dot v y := by
      rw [← dot_turn (vector (d.plane (d.tree.parent i)) (d.plane i.succ)) (s i).val u,
        Chart.reverse_turn]
    have z (p q : V) : dot u (p+q) = dot u p + dot u q := by simp [dot]; ring
    rw [z,e,dot_minus,h]
    ring

def VertexBound (T : Plan.Table d) (s : Fin (n+16) → Time) (f : Face n) (w : V) (c : ℝ) :=
    ∀ v ∈ vertices n, f ∈ corners v → dot w (place d s (number f) (T.atPoint v)) ≤ c

theorem VertexBound.all {T : Plan.Table d} {f : Face n} {w x : V} {c : ℝ}
    (h : VertexBound T s f w c) (e : d.onFace (number f) x) :
    dot w (place d s (number f) x) ≤ c := by
  obtain ⟨u,b,r⟩ := affine_path d s (d.tree.path (number f)) w
  unfold place
  rw [r,←le_sub_iff_add_le]
  apply Corner.face_upper T.all_forms (fun y hy => (T.vertices_valid y hy).1) _ e
  intro y hy ey
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  rw [le_sub_iff_add_le,←r]
  exact h v hv ((T.meets hv _).mp ey)

def Opposed (T : Plan.Table d) (s : Fin (n+16) → Time) (g : Face n) :=
    ∃ w : V, ∃ k l : ℝ, k < l ∧ VertexBound T s g w k ∧
    ∀ f : Face n, member (number f) → number f ≠ base n → VertexBound T s f (-w) (-l)

theorem Opposed.miss {T : Plan.Table d} {g : Face n} (h : Opposed T s g) (p q : d.Point)
    (m : member p.face) (off : p.face ≠ base n) (eq : number g = q.face) :
    ¬ d.motion.Touch s p q := by
  obtain ⟨w,k,l,e,a,b⟩ := h
  have c := b (face p.face) (by simpa) (by simpa)
  have r := c.all (x:=p.p) (by rw [number_face]; exact p.mem)
  have t := a.all (x:=q.p) (by rw [eq]; exact q.mem)
  intro z
  change place d s p.face p.p = place d s q.face q.p at z
  rw [number_face,z,show ∀ y, dot (-w) y = -dot w y by intro y;simp [dot];ring] at r
  rw [eq] at t
  exact e.not_ge ((neg_le_neg_iff.mp r).trans t)

end
end Bloom.Spatial.Panel.Strip

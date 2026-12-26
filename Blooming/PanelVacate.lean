import Blooming.PanelTube

namespace Bloom.Spatial.Panel
noncomputable section
variable {n : Nat} {d : Solid n} {i : Fin n} {x y : V}

theorem reverse_side (s : Fin n → Time) (h : d.onFace (d.tree.parent i) x) :
    d.offset (d.tree.parent i) ≤
      dot (d.plane (d.tree.parent i)) (Link.undo d i s x) := by
  let f := d.tree.parent i
  have adj : 0 < 1 + dot (d.plane f) (d.plane i.succ) := by
    rw [dot_swap]
    exact d.adjacent _
  have pc : dot (d.plane f) (x-d.pin i) = 0 := by
    rw [dot_minus,h.2,d.parent,sub_self]
  rw [Link.undo,dot_plus,d.parent]
  apply le_add_of_nonneg_right
  rcases (s i).property.1.eq_or_lt with t|t
  · rw [← t,at_zero,pc]
  rcases (h.1 i.succ).lt_or_eq with e|e
  · exact (Solid.lift_normal (d.unit _) pc
      (by rw [dot_minus,d.child];exact sub_neg.mpr e) adj t).le
  · have z : dot (d.plane i.succ) (x-d.pin i) = 0 := by rw [dot_minus,e,d.child,sub_self]
    rw [axis _ _ (axis_of_faces pc z),pc]

theorem avoid_parent (s : Fin n → Time) (h : d.onFace (d.tree.parent i) x)
    (a : dot (d.plane (d.tree.parent i)) y < d.offset (d.tree.parent i)) :
    place d s i.succ y ≠ place d s (d.tree.parent i) x := by
  intro e
  have k := place_inj _ _ _ (e.trans (Link.undo_place (i:=i) x).symm)
  exact a.not_ge (k.symm ▸ reverse_side (i:=i) s h)

def pull (d : Solid n) (i : Fin n) (w : V) :=
  turn (vector (d.plane (d.tree.parent i)) (d.plane i.succ)) 1 w

theorem support {z : V} (f : dot (d.plane i.succ) z = d.offset i.succ)
    (g : dot (d.plane (d.tree.parent i)) z = d.offset (d.tree.parent i))
    (w : V) (x : V) :
    dot w ((d.hinge i).act 1 x) - dot w z = dot (pull d i w) (x-z) := by
  rw [← dot_minus]
  conv => lhs; arg 2; rhs; rw [← d.fixes i z f g 1]
  simp only [Solid.hinge,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right]
  rw [← dot_turn (vector (d.plane (d.tree.parent i)) (d.plane i.succ)) 1 w,
    Chart.reverse_turn]
  rfl

end
end Bloom.Spatial.Panel

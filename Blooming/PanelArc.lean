import Blooming.PanelHeight

namespace Bloom.Spatial.Panel
noncomputable section
theorem arc_pos {n w x : V} (beginning : 0 < dot n x)
    (initial : 0 ≤ dot n (cross w x)) (last : 0 < dot n (turn w 1 x)) (t : Time) :
    0 < dot n (turn w t.val x) := by
  have eq (v : ℝ) : denom w v * dot n (turn w v x) =
      denom w v * dot n x + 2*v*dot n (cross w x) + 2*v^2*dot n (cross w (cross w x)) := by
    rw [turn,dot_plus,dot_plus,dot_right,dot_right]
    have h := denom_pos w v
    field_simp
  have e : denom w t.val * dot n (turn w t.val x) =
      (1-t.val^2)*dot n x + t.val^2*(denom w 1 * dot n (turn w 1 x)) +
        2*t.val*(1-t.val)*dot n (cross w x) := by
    rw [eq,eq]
    unfold denom
    ring
  rcases t.property.2.eq_or_lt with u|u
  · rwa [u]
  have h := t.property.1
  have j : 0 < 1 - t.val^2 := by nlinarith
  have k : 0 < 1 - t.val := sub_pos.mpr u
  have p := denom_pos w 1
  exact pos_of_mul_pos_right (e.symm ▸ (by positivity : 0 <
    (1-t.val^2)*dot n x + t.val^2*(denom w 1 * dot n (turn w 1 x)) +
    2*t.val*(1-t.val)*dot n (cross w x))) (denom_pos w _).le

theorem release_pos {n i c y : V} (ui : sq i = 1) (uc : sq c = 1)
    (adj : 0 < 1+dot i c) (p : 0 < dot n y)
    (a : 0 ≤ dot i y * dot n c - dot c y * dot n i)
    (b : 0 < dot n y + 2*dot i y*dot n c -
      ((dot n i + dot n c)/(1+dot i c)) * (dot i y + dot c y)) (t : Time) :
    0 < dot n (turn (vector i c) t.val y) := by
  apply arc_pos p _ _ t
  · rw [vector,left_scale,double_cross,dot_right,dot_minus,dot_right,dot_right]
    exact mul_nonneg (inv_pos.mpr adj).le a
  rw [full_matrix ui uc adj,dot_minus,dot_plus,dot_right,dot_right,dot_plus]
  convert b using 1
  ring

end
end Bloom.Spatial.Panel

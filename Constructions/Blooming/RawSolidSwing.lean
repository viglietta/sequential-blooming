import Blooming.RawSolid

namespace Bloom.Spatial
variable {n : Nat}

theorem swing_cross (a b : V) : sq (cross a b) = sq a * sq b - (dot a b)^2 := by
  simp [sq,dot,cross]
  ring

theorem swing_sum (a b : V) : sq (a+b) + sq (a-b) = 2*(sq a + sq b) := by
  simp [sq,dot]
  ring

theorem swing_turn (w x : V) (t : Time) :
    sq (turn w t.val x - x) ≤ 4 * sq w * sq x := by
  let y := turn w t.val x
  have eq : y - x = t.val • cross w (y + x) := cayley w t.val x
  have same : sq y = sq x := norm (cayley w t.val x)
  have cap : sq (y+x) ≤ 4 * sq x := by
    linarith [swing_sum y x,nonneg (y-x)]
  have time_bound : t.val^2 ≤ 1 := by nlinarith [t.property.1,t.property.2]
  calc
    sq (y-x) = t.val^2 * sq (cross w (y+x)) := by rw [eq,square_scale]
    _ ≤ sq (cross w (y+x)) := mul_le_of_le_one_left (nonneg _) time_bound
    _ ≤ sq w * sq (y+x) := by rw [swing_cross]; exact sub_le_self _ (sq_nonneg _)
    _ ≤ sq w * (4 * sq x) := mul_le_mul_of_nonneg_left cap (nonneg w)
    _ = 4 * sq w * sq x := by ring

namespace Solid
variable (d : Solid n)

theorem swing (i : Fin n) (x : V) (t : Time) :
    sq ((d.hinge i).act t.val x - x) ≤ 4 * sq (d.hinge i).w * sq (x-d.pin i) := by
  have eq : (d.hinge i).act t.val x - x =
      turn (d.hinge i).w t.val (x-d.pin i) - (x-d.pin i) := by
    change d.pin i + turn (d.hinge i).w t.val (x-d.pin i) - x = _
    abel
  rw [eq]
  exact swing_turn _ _ t

theorem swing_small (i : Fin n) (x : V) (t : Time)
    (hw : sq (d.hinge i).w ≤ (1:ℝ)/1000000)
    (hx : sq x ≤ 100000000) (hp : sq (d.pin i) ≤ 100000000) :
    sq ((d.hinge i).act t.val x - x) ≤ 1600 := by
  have cap : sq (x-d.pin i) ≤ 400000000 := by
    linarith [swing_sum x (d.pin i),nonneg (x+d.pin i)]
  refine le_trans (d.swing i x t) ?_
  calc
    _ ≤ 4 * ((1:ℝ)/1000000) * 400000000 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) cap (nonneg _) (by norm_num)
    _ = 1600 := by norm_num
end Solid

theorem swing_vector {a b : V} (h : 0 ≤ dot a b) :
    sq (vector a b) ≤ sq (cross a b) := by
  rw [vector,square_scale]
  have e : 0 ≤ (1+dot a b)⁻¹ := by positivity
  have p : (1+dot a b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact mul_le_of_le_one_left (nonneg _) (by nlinarith)

theorem swing_dir {a b : V} (ha : 0 < sq a) (hb : 0 < sq b)
    (angle : 0 ≤ dot a b)
    (narrow : 1000000 * (sq a*sq b - (dot a b)^2) ≤ sq a*sq b) :
    sq (vector (dir a) (dir b)) ≤ (1:ℝ)/1000000 := by
  have e : 0 ≤ dot (dir a) (dir b) := by
    rw [dir,dir,dot_left,dot_right]
    exact mul_nonneg (one_div_pos.mpr (mag_pos ha)).le
      (mul_nonneg (one_div_pos.mpr (mag_pos hb)).le angle)
  refine le_trans (swing_vector e) ?_
  have z : sq (cross (dir a) (dir b)) = sq (cross a b) / (sq a*sq b) := by
    rw [dir,dir,left_scale,cross_smul,square_scale,square_scale,div_pow,div_pow,mag_sq,mag_sq]
    ring
  rw [z,div_le_div_iff₀ (mul_pos ha hb) (by norm_num),swing_cross]
  linarith

end Bloom.Spatial

namespace Bloom.Plan.Raw
open Spatial Target Pattern
variable {n : Nat} (r : Raw n)
abbrev childForm (i : Fin (n+16)) := r.normal (face i.succ)
abbrev parentForm (i : Fin (n+16)) := r.normal (face ((Pattern.tree n).parent i))

namespace Signs
variable {r} (s : r.Signs)

theorem swing_axis (i : Fin (n+16))
    (angle : 0 ≤ qdot (r.childForm i) (r.parentForm i))
    (narrow : 1000000*(qdot (r.childForm i) (r.childForm i) * qdot (r.parentForm i) (r.parentForm i) -
      (qdot (r.childForm i) (r.parentForm i))^2) ≤
      qdot (r.childForm i) (r.childForm i) * qdot (r.parentForm i) (r.parentForm i)) :
    Spatial.sq (s.body.hinge i).w ≤ (1:ℝ)/1000000 := by
  apply swing_dir (s.normal_pos (face i.succ)) (s.normal_pos (face ((Pattern.tree n).parent i)))
  · rw [← cast_dot]
    exact_mod_cast angle
  · simp only [Spatial.sq,← cast_dot]
    exact_mod_cast narrow

theorem pin_cap (i : Fin (n+16)) (M : ℚ)
    (cap : ∀ v ∈ vertices n, qdot (r.locate v) (r.locate v) ≤ M) :
    Spatial.sq (s.body.pin i) ≤ (M:ℝ) := by
  change dot (real (r.pin i)) (real (r.pin i)) ≤ (M:ℝ)
  rw [← cast_dot]
  exact_mod_cast cap _ (endpoint_spec s.positive i).1

theorem swing_small (i : Fin (n+16)) (x : V) (t : Time)
    (angle : 0 ≤ qdot (r.childForm i) (r.parentForm i))
    (narrow : 1000000*(qdot (r.childForm i) (r.childForm i) * qdot (r.parentForm i) (r.parentForm i) -
      (qdot (r.childForm i) (r.parentForm i))^2) ≤
      qdot (r.childForm i) (r.childForm i) * qdot (r.parentForm i) (r.parentForm i))
    (hx : Spatial.sq x ≤ 100000000) (hp : Spatial.sq (s.body.pin i) ≤ 100000000) :
    Spatial.sq ((s.body.hinge i).act t.val x - x) ≤ 1600 :=
  s.body.swing_small i x t (s.swing_axis i angle narrow) hx hp

theorem radius (x : V) (M : ℚ)
    (cap : ∀ v ∈ vertices n, qdot (r.locate v) (r.locate v) ≤ M)
    (hx : s.body.contains x) : Spatial.sq x ≤ (M:ℝ) := by
  obtain ⟨p,hp,h⟩ := s.table.all_forms x
  have high := h x hx
  have u : Spatial.sq p ≤ (M:ℝ) := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    change dot (real (r.locate v)) (real (r.locate v)) ≤ (M:ℝ)
    rw [← cast_dot]
    exact_mod_cast cap v hv
  have v : Spatial.sq (x-p) = Spatial.sq x - 2 * dot x p + Spatial.sq p := by
    simp [Spatial.sq,dot]
    ring
  change Spatial.sq x ≤ _ at high
  linarith [Spatial.nonneg (x-p)]

theorem swing_contained (i : Fin (n+16)) (x : V) (t : Time)
    (angle : 0 ≤ qdot (r.childForm i) (r.parentForm i))
    (narrow : 1000000*(qdot (r.childForm i) (r.childForm i) * qdot (r.parentForm i) (r.parentForm i) -
      (qdot (r.childForm i) (r.parentForm i))^2) ≤
      qdot (r.childForm i) (r.childForm i) * qdot (r.parentForm i) (r.parentForm i))
    (cap : ∀ v ∈ vertices n, qdot (r.locate v) (r.locate v) ≤ 100000000)
    (hx : s.body.contains x) :
    Spatial.sq ((s.body.hinge i).act t.val x - x) ≤ 1600 := by
  apply s.swing_small i x t angle narrow
  · exact_mod_cast s.radius x _ cap hx
  · exact_mod_cast s.pin_cap i _ cap

end Signs
end Bloom.Plan.Raw

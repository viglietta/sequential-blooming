import Blooming.AngularSmallGraph

namespace Bloom.Angular.Fan
open Spatial Realize Pattern Plan
noncomputable section
variable {n : Nat} {r : Raw n} {f : Mesh.Frame n} {κ : ℝ}
variable {a : Axes} {δ : ℝ}

structure Sound (a : Axes) : Prop where
  ceiling : mag a.S ≤ 2
  volume : 1/2 ≤ |dot a.R (cross a.D a.S)|

theorem scale_length (t : ℝ) (x : V) : mag (t • x) = |t| * mag x := by
  rw [mag,square_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem Sound.inverse (e : Sound a) (x : V) :
    mag x ≤ 8*(|dot x a.R|+|dot x a.D|+|dot x a.S|) := by
  have reconstruct : (dot a.R (cross a.D a.S)) • x =
      (dot x a.R) • cross a.D a.S + (dot x a.D) • cross a.S a.R +
        (dot x a.S) • cross a.R a.D := by
    ext <;> simp [dot,cross] <;> ring
  have bound (p q : V) (u : mag p ≤ 2) (v : mag q ≤ 2) (z : ℝ) :
      mag (z • cross p q) ≤ |z| * 4 := by
    rw [scale_length]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (mag_cross ..).trans ((mul_le_mul u v (mag_nn _) (by norm_num)).trans (by norm_num))
  have q : mag ((dot a.R (cross a.D a.S)) • x) ≤
      |dot x a.R| * 4 + |dot x a.D| * 4 + |dot x a.S| * 4 := by
    rw [reconstruct]
    exact (mag_add ..).trans (add_le_add
      ((mag_add ..).trans (add_le_add (bound _ _ a.depth e.ceiling _)
        (bound _ _ e.ceiling a.radial _))) (bound _ _ a.radial a.depth _))
  rw [scale_length] at q
  linarith only [q,mul_le_mul_of_nonneg_right e.volume (mag_nn x)]

theorem Graph.radius {x : V} (e : Graph a r f δ κ) (s : r.Signs) (d : Sound a)
    (u : f.Small δ κ) (j : Nat) (h : j ≤ n) (p : 0 < j)
    (m : s.body.onFace (number (F j h)) x) : mag x ≤ 6728 := by
  obtain ⟨⟨l,b⟩,⟨z,w⟩,v⟩ := e.coords s u j h p m
  have r := d.inverse x
  rw [abs_of_pos (by linarith only [l] : 0 < dot x a.R),abs_of_nonneg z] at r
  linarith only [r,b,w,v,u.budget,u.one]

theorem Graph.pin (e : Graph a r f δ κ) (s : r.Signs) (d : Sound a)
    (u : f.Small δ κ) (i : Fin n) :
    mag (s.body.pin (idx (.inr i))) ≤ 6728 := by
  apply e.radius s d u (i.val+1) i.isLt (Nat.succ_pos _)
  rw [F_succ]
  exact ⟨s.table.pins (idx (.inr i)),s.body.child (idx (.inr i))⟩

theorem Graph.last (e : Graph a r f δ κ) (s : r.Signs) (d : Sound a)
    (u : f.Small δ κ) :
    mag (s.body.pin (idx (.inl .guard))) ≤ 6728 := by
  apply e.radius s d u n le_rfl s.positive
  refine ⟨s.table.pins _,?_⟩
  have h := s.body.parent (idx (.inl .guard))
  rw [s.table.fixed,tree_parent] at h
  exact h

end
end Bloom.Angular.Fan

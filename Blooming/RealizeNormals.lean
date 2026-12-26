import Blooming.RealizeOrder

namespace Bloom.Realize
noncomputable section
open Spatial Filter Topology

theorem cross_dir {n x y : V} (u : Spatial.sq n = 1) (a : dot n x = 0)
    (b : dot n y = 0) : cross x y = dot (cross x y) n • n := by
  apply sub_eq_zero.mp
  apply sq_zero
  rw [Spatial.sq,dot_swap,Solid.dot_diff]
  have e := PhysicalTest.proportional u a b (cross x y - dot (cross x y) n • n)
  rw [dot_swap,dot_swap _ (_ • n),dot_left,e,sub_self]

theorem unit_dir {n : V} (u : Spatial.sq n = 1) : dir n = n := by
  rw [dir,mag_unit u,div_one,one_smul]

theorem out_dir {n x y z : V} (u : Spatial.sq n = 1) (a : dot n x = 0)
    (b : dot n y = 0) (l : dot n z ≤ 0) (p : dot (cross x y) z < 0) :
    dir (cross x y) = n := by
  have q := PhysicalTest.proportional u a b z
  have v : 0 < dot (cross x y) n := by
    by_contra! h
    exact p.not_ge (q.symm ▸ mul_nonneg_of_nonpos_of_nonpos h l)
  rw [cross_dir u a b,dir_scale v,unit_dir u]

theorem sq_pos {n : V} (h : n ≠ 0) : 0 < Spatial.sq n :=
  lt_of_le_of_ne (nonneg _) (fun e => h (sq_zero e.symm))

theorem nominal_dir {n x y z : V} (h : 0 < dot n (cross x y))
    (a : dot n x = 0) (b : dot n y = 0) (l : dot n z < 0) :
    dir (cross x y) = dir n ∧ dot (cross x y) z < 0 := by
  have v : n ≠ 0 := by intro e;simp [e,dot] at h
  have m := sq_pos v
  have u := dir_unit m
  have f : dot (dir n) x = 0 := by rw [dir,dot_left,a,mul_zero]
  have g : dot (dir n) y = 0 := by rw [dir,dot_left,b,mul_zero]
  have p : 0 < dot (cross x y) (dir n) := by
    rw [dot_swap,dir,dot_left]
    exact mul_pos (one_div_pos.mpr (mag_pos m)) h
  have q : dot (dir n) z < 0 := by
    rw [dir,dot_left]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr (mag_pos m)) l
  rw [cross_dir u f g,dir_scale p,unit_dir u,dot_left]
  exact ⟨rfl,mul_neg_of_pos_of_neg p q⟩

variable {α : Type} {ℱ : Filter α} {F : α → Data}

theorem tend_dot {p q : α → V} {x y : V} (l : Tendsto p ℱ (𝓝 x)) (u : Tendsto q ℱ (𝓝 y)) :
    Tendsto (fun i => dot (p i) (q i)) ℱ (𝓝 (dot x y)) := by
  have c : Continuous (fun t : V × V => dot t.1 t.2) := by unfold dot;fun_prop
  exact (c.tendsto (x,y)).comp (l.prodMk_nhds u)

theorem tend_cross {p q : α → V} {x y : V} (l : Tendsto p ℱ (𝓝 x)) (u : Tendsto q ℱ (𝓝 y)) :
    Tendsto (fun i => cross (p i) (q i)) ℱ (𝓝 (cross x y)) := by
  have c : Continuous (fun t : V × V => cross t.1 t.2) := by unfold cross;fun_prop
  exact (c.tendsto (x,y)).comp (l.prodMk_nhds u)

theorem tend_dir {p : α → V} {x : V} (l : Tendsto p ℱ (𝓝 x)) (m : x ≠ 0) :
    Tendsto (fun i => dir (p i)) ℱ (𝓝 (dir x)) := by
  have u : Tendsto (fun i => mag (p i)) ℱ (𝓝 (mag x)) := (tend_dot l l).sqrt
  exact (tendsto_const_nhds.div u (mag_pos (sq_pos m)).ne').smul l

theorem normal_limit {n x y z : V} {N X Y Z : α → V} (m : dir (cross x y) = n)
    (p : dot (cross x y) z < 0)
    (l : Tendsto X ℱ (𝓝 x)) (u : Tendsto Y ℱ (𝓝 y)) (w : Tendsto Z ℱ (𝓝 z))
    (unit : ∀ i, Spatial.sq (N i) = 1)
    (a : ∀ i, dot (N i) (X i) = 0) (b : ∀ i, dot (N i) (Y i) = 0)
    (c : ∀ i, dot (N i) (Z i) ≤ 0) : Tendsto N ℱ (𝓝 n) := by
  have h := tend_cross l u
  have q : cross x y ≠ 0 := by intro e;rw [e] at p;simp [dot] at p
  rw [← m]
  apply (tend_dir h q).congr'
  filter_upwards [(tend_dot h w).eventually (gt_mem_nhds p)] with i t
  exact out_dir (unit i) (a i) (b i) (c i) t

end
end Bloom.Realize

import Blooming.PhysicalTestCollision

namespace Bloom.PhysicalTest
noncomputable section
open Spatial
open Cert.V (scale)
variable {r : Cert.Row ℝ} {t : ℝ}

def reduce (x : R3) (t : ℝ) (p : R3) := x + scale t (p-x)

def patch (r : Cert.Row ℝ) (t : ℝ) : Cert.Row ℝ :=
  let f := reduce r.hit t
  ⟨r.x,r.y,f r.p,f r.q,f r.r,r.tail.map f⟩

theorem patch_edges (r : Cert.Row ℝ) (t : ℝ) :
    (patch r t).edges = r.edges.map (Prod.map (reduce r.hit t) (reduce r.hit t)) := by
  rw [Cert.Row.edges,Cert.Row.edges,← List.zip_map]
  simp [patch]

theorem reduce_diff (x y z : R3) (t : ℝ) :
    vec (reduce z t x)-vec (reduce z t y) = t • (vec x-vec y) := by
  change mix (vec z) (vec x) t - mix (vec z) (vec y) t = _
  simp only [mix,add_sub_add_left_eq_sub,←smul_sub,sub_sub_sub_cancel_right]

theorem patch_axis (r : Cert.Row ℝ) (t : ℝ) :
    vec (patch r t).N = t^2 • vec r.N := by
  change cross (vec (reduce _ _ r.q)-vec (reduce _ _ r.p))
    (vec (reduce _ _ r.r)-vec (reduce _ _ r.p)) = _
  rw [reduce_diff,reduce_diff,cross_smul]
  have a (x y : V) : cross (t • x) y = t • cross x y := by
    ext <;> simp [cross] <;> ring
  rw [a,smul_smul,pow_two]
  rfl

theorem scaled (h : r.Transverse) (t : ℝ) (x : R3) :
    Cert.V.dot (patch r t).N (x-(patch r t).p) =
      t^2*Cert.V.dot r.N (x-r.p) := by
  have g : dot (vec r.N) (vec r.hit-vec r.p) = 0 := h.2.2.2.1
  rw [Solid.dot_diff] at g
  change dot (vec (patch r t).N) (vec x-mix (vec r.hit) (vec r.p) t) =
    t^2*dot (vec r.N) (vec x-vec r.p)
  rw [patch_axis,show ∀ a b : V, dot (t^2 • a) b = t^2*dot a b from
    by intros;simp [dot];ring,Solid.dot_diff,mix_dot,Solid.dot_diff,sub_eq_zero.mp g]
  ring

theorem patch_hit (h : r.Transverse) (l : 0 < t) : (patch r t).hit = r.hit := by
  have m (s : Cert.Row ℝ) : Cert.V.dot s.N (s.y-s.p) = -s.u := by
    change dot (vec s.N) (vec s.y-vec s.p) = -dot (vec s.N) (vec s.p-vec s.y)
    rw [Solid.dot_diff,Solid.dot_diff];ring
  have v : (patch r t).v = t^2*r.v := scaled h t r.x
  have u : (patch r t).u = t^2*r.u := by
    have e := scaled h t r.y
    rw [m r] at e
    linarith only [e,show Cert.V.dot (patch r t).N (r.y-(patch r t).p) =
      -(patch r t).u from m (patch r t)]
  have pu : 0 < r.u := by linarith [m r,h.2.1]
  have pv : 0 < r.v := h.1
  have w : 0 < r.u+r.v := add_pos pu pv
  rw [Cert.Row.hit,u,v,Cert.Row.hit]
  simp only [Cert.V.center,← mul_add,Cert.V.scale,Cert.V.add_eq,patch]
  congr 1 <;> field_simp

theorem orientation (r : Cert.Row ℝ) (t : ℝ) (x y : R3) :
    let f := reduce r.hit t
    Cert.V.dot (Cert.V.cross (patch r t).N (f y-f x)) (r.hit-f x) =
      t^4*Cert.V.dot (Cert.V.cross r.N (y-x)) (r.hit-x) := by
  intro f
  have g : vec r.hit - vec (f x) = t • (vec r.hit-vec x) := by
    change vec r.hit - mix (vec r.hit) (vec x) t = _
    simp only [mix,sub_add_cancel_left,←smul_neg,neg_sub]
  have a (x y : V) : cross (t^2 • x) y = t^2 • cross x y := by
    ext <;> simp [cross] <;> ring
  have b (x y : V) (v : ℝ) : dot (v • x) y = v * dot x y := by simp [dot];ring
  change dot (cross (vec (patch r t).N) (vec (f y)-vec (f x))) (vec r.hit-vec (f x)) =
    t^4 * dot (cross (vec r.N) (vec y-vec x)) (vec r.hit-vec x)
  rw [patch_axis,g]
  dsimp [f]
  rw [reduce_diff,a,cross_smul,b,b,Corner.mul];ring

theorem shrink (h : r.Transverse) (l : 0 < t) : (patch r t).Transverse := by
  obtain ⟨u,a,b,m⟩ := h.2.2.1
  refine ⟨?_,?_,⟨u,a,b,(patch_hit h l).trans m⟩,?_,?_⟩
  · change 0 < Cert.V.dot (patch r t).N (r.x-(patch r t).p)
    rw [scaled h]; exact mul_pos (sq_pos_of_pos l) h.1
  · change Cert.V.dot (patch r t).N (r.y-(patch r t).p) < 0
    rw [scaled h]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos l) h.2.1
  · rw [patch_hit h l,scaled h,h.2.2.2.1,mul_zero]
  intro e p
  rw [patch_edges] at p
  obtain ⟨⟨x,y⟩,v,rfl⟩ := List.mem_map.mp p
  rw [patch_hit h l]
  exact (orientation r t x y).symm ▸ mul_pos (pow_pos l 4) (h.2.2.2.2 (x,y) v)

end
end Bloom.PhysicalTest

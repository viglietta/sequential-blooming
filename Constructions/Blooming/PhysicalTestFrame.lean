import Blooming.PhysicalTestCycle

namespace Bloom.PhysicalTest
noncomputable section
open Spatial
variable {n : Nat} {d : Solid n} {s : Fin n → Time} {a b : Fin (n+1)}
    {r : Cert.Row ℝ}

def normal (d : Solid n) (s : Fin n → Time) (b : Fin (n+1)) (i : Fin (n+1)) :=
  d.world s b (d.plane i) - d.world s b 0

theorem transport (d : Solid n) (s : Fin n → Time) (b : Fin (n+1)) (x y u v : V) :
    dot (d.world s b x - d.world s b y) (d.world s b u - d.world s b v) =
      dot (x-y) (u-v) := by
  unfold Solid.world
  induction d.tree.path b with
  | nil => rfl
  | cons i l ih =>
    let f := (d.hinge i).act (s i).val
    let p := d.action.place s l
    change dot (f (p x)-f (p y)) (f (p u)-f (p v)) = _
    simp only [f,Hinge.act,add_sub_add_left_eq_sub,turn_diff,sub_sub_sub_cancel_right,dot_turn]
    exact ih

theorem unit (d : Solid n) (s : Fin n → Time) (b i : Fin (n+1)) :
    dot (normal d s b i) (normal d s b i) = 1 := by
  rw [normal,transport,sub_zero]
  exact d.unit i

theorem evaluate (d : Solid n) (s : Fin n → Time) (b i : Fin (n+1)) (u v : V) :
    dot (normal d s b i) (d.world s b u - d.world s b v) =
      dot (d.plane i) u - dot (d.plane i) v := by
  rw [normal,transport,sub_zero,Solid.dot_diff]

abbrev R3 := Cert.V ℝ

def Sample (d : Solid n) (s : Fin n → Time) (a : Fin (n+1)) (x : R3) :=
  ∃ p, d.onFace a p ∧ d.world s a p = vec x

structure Placed (d : Solid n) (s : Fin n → Time) (a b : Fin (n+1)) (r : Cert.Row ℝ) : Prop where
  distinct : a ≠ b
  x : Sample d s a r.x
  y : Sample d s a r.y
  target : ∀ u ∈ r.p::r.q::r.r::r.tail, Sample d s b u

theorem point_on {x y : R3} (a : Sample d s b x) (c : Sample d s b y) :
    dot (normal d s b b) (vec x-vec y) = 0 := by
  obtain ⟨u,p,e⟩ := a
  obtain ⟨v,q,f⟩ := c
  rw [←e,←f,evaluate,p.2,q.2,sub_self]

theorem proportional {n x y : V} (h : dot n n = 1)
    (p : dot n x = 0) (q : dot n y = 0) (v : V) :
    dot (cross x y) v = dot (cross x y) n * dot n v := by
  have eq : dot (cross x y) v * dot n n = dot (cross x y) n * dot n v +
      dot n x * dot (cross y v) n + dot n y * dot (cross v x) n := by
    simp only [dot,cross];ring
  rw [h,p,q,mul_one,zero_mul,zero_mul,add_zero,add_zero] at eq
  exact eq

def gain (d : Solid n) (s : Fin n → Time) (b : Fin (n+1)) (r : Cert.Row ℝ) :=
  dot (vec r.N) (normal d s b b)

theorem row_plane (p : Placed d s a b r) (w : V) :
    dot (vec r.N) (d.world s b w - vec r.p) =
      gain d s b r * (dot (d.plane b) w - d.offset b) := by
  have m := p.target _ List.mem_cons_self
  have u := point_on (p.target r.q (by simp)) m
  have v := point_on (p.target r.r (by simp)) m
  have h : dot (vec r.N) (d.world s b w - vec r.p) =
      gain d s b r * dot (normal d s b b) (d.world s b w - vec r.p) :=
    proportional (unit ..) u v _
  obtain ⟨x,z,e⟩ := m
  rw [h,←e,evaluate,z.2]

theorem source_plane (p : Placed d s a b r) (w : V) {x : R3} (e : d.world s a w = vec x) :
    Cert.V.dot r.N (x-r.p) = gain d s b r * d.signed s a b w := by
  have h := row_plane p (d.relative s a b w)
  rw [Solid.common,e] at h
  exact h

end
end Bloom.PhysicalTest

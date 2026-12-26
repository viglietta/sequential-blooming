import Blooming.FlatChord

namespace Bloom.Spatial
noncomputable section

def part (b u p : V) (c μ : ℝ) (x a : V) :=
  (dot u (x-p) - μ * (c - dot b x)) * dot a b + (c - dot b x) * dot u a

def score (a b u p : V) (c μ : ℝ) (x : V) :=
  mag b * part b u p c μ x a + mag a * part b u p c μ x b

theorem affine_part (b u p : V) (c μ : ℝ) (a : V) :
    ∃ v : V, ∃ k : ℝ, ∀ x, part b u p c μ x a = dot v x + k := by
  refine ⟨dot a b • u + (μ * dot a b - dot u a) • b,
    -(dot u p + μ*c) * dot a b + c * dot u a,fun x => ?_⟩
  rw [part,dot_minus,dot_swap (_+_) x,dot_plus,dot_right,dot_right,dot_swap x u,dot_swap x b]
  ring

theorem affine_score (a b u p : V) (c μ : ℝ) :
    ∃ v : V, ∃ k : ℝ, ∀ x, score a b u p c μ x = dot v x + k := by
  obtain ⟨v,k,h⟩ := affine_part b u p c μ a
  obtain ⟨w,l,g⟩ := affine_part b u p c μ b
  refine ⟨mag b • v + mag a • w,mag b*k + mag a*l,fun x => ?_⟩
  rw [score,h,g,dot_swap (_+_) x,dot_plus,dot_right,dot_right,dot_swap x v,dot_swap x w]
  ring

namespace Solid
variable {n : Nat} {d : Solid n} {i : Fin n}
theorem score_identity {x a b : V} {c : ℝ}
    (h : d.onFace i.succ x) (ha : 0 < sq a) (hb : 0 < sq b)
    (A : d.plane i.succ = dir a) (B : d.plane (d.tree.parent i) = dir b)
    (C : d.offset (d.tree.parent i) = 1/mag b*c) (u p : V) (μ : ℝ) :
    score a b u p c μ x = mag a * (mag b)^2 * (1+dot (dir a) (dir b)) *
      (dot u (d.lift i x - p) - μ * (c-dot b x)) := by
  have adj := d.adjacent i
  rw [A,B] at adj
  have ma := mag_pos ha
  have mb := mag_pos hb
  have e : dot u (d.lift i x - p) = dot u (x-p) +
      ((c - dot b x) / mag b / (1 + dot (dir a) (dir b))) *
        (dot u a / mag a + dot u b / mag b) := by
    rw [chord h,C,A,B,dot_minus,dot_plus u x,dot_right,dot_plus,dot_minus]
    have e1 : 1 / mag b * c - dot (dir b) x = (c - dot b x) / mag b := by
      rw [dir,dot_left]; ring
    have e2 : dot u (dir a) + dot u (dir b) = dot u a / mag a + dot u b / mag b := by
      rw [dir,dir,dot_right,dot_right];ring
    rw [e1,e2]
    ring
  have id : mag a * mag b * (1 + dot (dir a) (dir b)) = mag a * mag b + dot a b := by
    rw [dir,dir,dot_left,dot_right]
    field_simp
  rw [e,score,part,part,show dot b b = mag b ^ 2 from (mag_sq b).symm]
  generalize h1 : dot (dir a) (dir b) = z at *
  field_simp
  linear_combination (-(dot u (x-p) - μ * (c-dot b x))*mag b) * id

end Solid
end
end Bloom.Spatial

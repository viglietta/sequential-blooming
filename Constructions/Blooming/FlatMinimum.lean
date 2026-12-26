import Blooming.FlatScore

namespace Bloom.Spatial
def pass (strict : Bool) (x : ℝ) := 0 ≤ x ∧ (strict = true → 0 < x)
theorem pass.monotone {strict : Bool} {x y : ℝ} (p : pass strict x) (h : x ≤ y) :
    pass strict y := ⟨p.1.trans h,fun e => (p.2 e).trans_le h⟩

theorem pass.scale {strict : Bool} {x k : ℝ} (h : 0 < k) :
    pass strict (k*x) ↔ pass strict x := by
  simp only [pass,mul_nonneg_iff_of_pos_left h,mul_pos_iff_of_pos_left h]
end Bloom.Spatial

namespace Bloom.Plan.Raw.Signs
open Pattern Spatial Target
noncomputable section
variable {n : Nat} {r : Raw n} (s : r.Signs)

theorem from_corners {f : Face n} {x : V} (hx : s.body.onFace (number f) x)
    {L : V → ℝ} (lin : ∃ v : V, ∃ k : ℝ, ∀ y, L y = dot v y + k) {strict : Bool}
    (h : ∀ y ∈ vertices n, f ∈ corners y → pass strict (L (real (r.locate y)))) :
    pass strict (L x) := by
  obtain ⟨v,k,e⟩ := lin
  let I := (vertices n).toFinset.filter (fun y => f ∈ corners y)
  obtain ⟨p,hp,atp⟩ := s.occurs f
  have existsI : I.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp,atp⟩⟩
  obtain ⟨z,hz,lo⟩ := Finset.exists_min_image I (fun y => dot v (real (r.locate y))) existsI
  obtain ⟨hz1,hz2⟩ := Finset.mem_filter.mp hz
  apply (h z (List.mem_toFinset.mp hz1) hz2).monotone
  rw [e,e]
  apply add_le_add_left
  have flip (y : V) : dot (-v) y = -dot v y := by simp [dot];ring
  have up : dot (-v) x ≤ -dot v (real (r.locate z)) := by
    refine s.on_face _ ?_ hx
    intro y hy k
    rw [flip]
    exact neg_le_neg (lo y (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy,k⟩))
  rw [flip] at up
  exact neg_le_neg_iff.mp up

theorem lifted (i : Fin (n+16)) {u p : V} {μ : ℝ} {strict : Bool}
    (each : ∀ z ∈ vertices n, face i.succ ∈ corners z → pass strict
      (score (real (r.childForm i)) (real (r.parentForm i)) u p
      (r.offset (face ((Pattern.tree n).parent i))) μ (real (r.locate z))))
    {x : V} (hx : s.body.onFace i.succ x) :
    pass strict (dot u (s.body.lift i x - p) -
      μ * ((r.offset (face ((Pattern.tree n).parent i)):ℝ)-dot (real (r.parentForm i)) x)) := by
  have h := s.from_corners (f:=face i.succ) (x:=x) (by rw [number_face];exact hx)
    (affine_score _ _ _ _ _ _) each
  have ha := s.normal_pos (face i.succ)
  have hb := s.normal_pos (face ((Pattern.tree n).parent i))
  have ht := s.adjacent i
  erw [Solid.score_identity (c:=r.offset (face ((Pattern.tree n).parent i))) hx ha hb rfl rfl rfl] at h
  exact (pass.scale (mul_pos (mul_pos (mag_pos ha) (pow_pos (mag_pos hb) _)) ht)).mp h

end
end Bloom.Plan.Raw.Signs

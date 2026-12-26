import SampleOrder

namespace Bloom.Checking.Sampling
noncomputable section
private abbrev R := ℝ × ℝ × ℝ
private def put (x : ℝ) (p : R) : R := (x,p.1,p.2.1)

theorem eval_cast (h : Plane) (p : Point) : (evalQ h p : ℝ) = val h (real p) := by
  simp [evalQ,val,real]

private theorem sub_val (h k : Plane) (p : R) :
    val (sub h k) p = val h p - val k p := by
  simp only [sub,val,Rat.cast_sub]
  ring

private theorem flat (h : Plane) (e : h.1 = 0) (x : ℝ) (p : R) :
    val h (put x p) = val (drop h) p := by
  simp [val,put,drop,e]

private theorem factor (h : Plane) (n : h.1 ≠ 0) (x : ℝ) (p : R) :
    val h (put x p) = (h.1 : ℝ) * (x - val (root h) p) := by
  have t : (h.1 : ℝ) ≠ 0 := by exact_mod_cast n
  simp only [root,val,put,Rat.cast_sub,Rat.cast_mul,Rat.cast_inv,Rat.cast_zero]
  field_simp
  ring

private theorem scaled (a x y u v : ℝ)
    (l : u < x ↔ v < y) (r : x < u ↔ y < v) :
    (a*(y-v) = 0 ↔ a*(x-u) = 0) ∧ (a*(y-v) < 0 ↔ a*(x-u) < 0) := by
  have eq : y = v ↔ x = u := by
    simp only [le_antisymm_iff,← not_lt,l,r]
  simp only [mul_eq_zero,sub_eq_zero,eq,mul_neg_iff,sub_neg,sub_pos,l,r,iff_self,and_self]

private def same (hs : List Plane) (p : R) (q : Point) : Prop :=
  ∀ h ∈ hs, (val h (real q) = 0 ↔ val h p = 0) ∧ (val h (real q) < 0 ↔ val h p < 0)

private theorem extend (hs : List Plane) (x : ℝ) (p : R) (qs : List Point)
    (ok : ∃ q ∈ qs, same (project hs) p q) :
    ∃ r ∈ step hs qs, same hs (put x p) r := by
  obtain ⟨q,hq,s⟩ := ok
  let A := fun h => val (root h) p
  let B := fun h => evalQ (root h) q
  have ord : ∀ i ∈ hs, ∀ j ∈ hs, A i < A j ↔ B i < B j := by
    intro i hi j hj
    have d : sub (root i) (root j) ∈ project hs :=
      List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩))
    have b := (s _ d).2.symm
    rw [sub_val,sub_val,sub_neg,sub_neg,← eval_cast,← eval_cast,Rat.cast_lt] at b
    exact b
  obtain ⟨y,hy,t⟩ := choose hs A B ord x
  refine ⟨(y,q.1,q.2.1),List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,?_⟩
  intro h hh
  change (val h (put y (real q)) = 0 ↔ _) ∧ (val h (put y (real q)) < 0 ↔ _)
  by_cases e : h.1 = 0
  · rw [flat h e,flat h e]
    exact s _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨h,hh,rfl⟩)))
  rw [factor h e,factor h e]
  have b := t h hh
  simp only [B,eval_cast] at b
  exact scaled _ _ _ _ _ b.1 b.2

theorem complete (hs : List Plane) (p : ℝ × ℝ × ℝ) :
    ∃ q ∈ samples hs, ∀ h ∈ hs,
      (val h (real q) = 0 ↔ val h p = 0) ∧ (val h (real q) < 0 ↔ val h p < 0) := by
  refine extend hs p.1 (p.2.1,p.2.2,0) _ ?_
  refine extend _ p.2.1 (p.2.2,0,0) _ ?_
  refine extend _ p.2.2 (0,0,0) _ ?_
  exact ⟨(0,0,0),by simp,by intro h _; simp [real]⟩

end
end Bloom.Checking.Sampling

import SampleData

namespace Bloom.Checking.Sampling
variable {α : Type}

private theorem greatest (ls : List α) (f : α → ℝ) (P : α → Prop)
    (ex : ∃ i ∈ ls, P i) :
    ∃ i ∈ ls, P i ∧ ∀ j ∈ ls, P j → f j ≤ f i := by
  induction ls with
  | nil => simp at ex
  | cons a ls ih =>
    by_cases e : ∃ i ∈ ls, P i
    · obtain ⟨b,hb,pb,ub⟩ := ih e
      by_cases h : P a ∧ f b ≤ f a
      · refine ⟨a,by simp,h.1,?_⟩
        intro j jh p
        rcases List.mem_cons.mp jh with rfl|q
        · exact le_rfl
        exact (ub _ q p).trans h.2
      refine ⟨b,List.mem_cons_of_mem _ hb,pb,?_⟩
      intro j jh p
      rcases List.mem_cons.mp jh with rfl|q
      · exact le_of_not_ge fun k => h ⟨p,k⟩
      exact ub _ q p
    obtain ⟨i,hi,pi⟩ := ex
    rcases List.mem_cons.mp hi with rfl|q
    · refine ⟨i,by simp,pi,?_⟩
      intro j jh p
      rcases List.mem_cons.mp jh with rfl|q
      · exact le_rfl
      exact (e ⟨j,q,p⟩).elim
    exact (e ⟨i,q,pi⟩).elim

theorem choose (ls : List α) (A : α → ℝ) (B : α → ℚ)
    (ord : ∀ i ∈ ls, ∀ j ∈ ls, A i < A j ↔ B i < B j) (x : ℝ) :
    ∃ y ∈ candidates (ls.map B), ∀ i ∈ ls,
      (A i < x ↔ (B i : ℝ) < y) ∧ (x < A i ↔ (y : ℝ) < B i) := by
  have mem {i} (hi : i ∈ ls) : B i ∈ ls.map B := List.mem_map.mpr ⟨i,hi,rfl⟩
  by_cases onRoot : ∃ i ∈ ls, A i = x
  · obtain ⟨i,hi,rfl⟩ := onRoot
    refine ⟨B i,?_,?_⟩
    · simp only [candidates,List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr (mem hi))))
    intro j hj
    simpa only [Rat.cast_lt] using And.intro (ord j hj i hi) (ord i hi j hj)
  have pick (y : ℚ) (lo : ∀ j ∈ ls, A j < x → B j < y)
      (hi : ∀ j ∈ ls, x < A j → y < B j) :
      ∀ i ∈ ls, (A i < x ↔ (B i : ℝ) < y) ∧ (x < A i ↔ (y : ℝ) < B i) := by
    intro i h
    simp only [Rat.cast_lt]
    rcases lt_trichotomy (A i) x with l|l|l
    · simp [l,lo i h l,not_lt_of_ge l.le,not_lt_of_ge (lo i h l).le]
    · exact (onRoot ⟨i,h,l⟩).elim
    simp [l,hi i h l,not_lt_of_ge l.le,not_lt_of_ge (hi i h l).le]
  have le {i j} (hi : i ∈ ls) (hj : j ∈ ls) (a : A i ≤ A j) : B i ≤ B j :=
    le_of_not_gt fun b => (not_lt_of_ge a) ((ord j hj i hi).mpr b)
  by_cases low : ∃ i ∈ ls, A i < x
  · obtain ⟨i,hi,ai,li⟩ := greatest ls A (fun i => A i < x) low
    have L : ∀ k ∈ ls, A k < x → B k ≤ B i := fun k h a => le h hi (li k h a)
    by_cases high : ∃ j ∈ ls, x < A j
    · obtain ⟨j,hj,aj,uj⟩ := greatest ls (fun t => -A t) (fun t => x < A t) high
      have U : ∀ k ∈ ls, x < A k → B j ≤ B k :=
        fun k h a => le hj h (neg_le_neg_iff.mp (uj k h a))
      have b := (ord i hi j hj).mp (lt_trans ai aj)
      refine ⟨(B i+B j)*(1/2),?_,pick _ ?_ ?_⟩
      · apply List.mem_append.mpr
        exact Or.inr (List.mem_flatMap.mpr ⟨B i,mem hi,List.mem_map.mpr ⟨B j,mem hj,rfl⟩⟩)
      · intro k h a
        exact lt_of_le_of_lt (L k h a) (by linarith)
      intro k h a
      exact lt_of_lt_of_le (by linarith) (U k h a)
    refine ⟨B i + 1,?_,pick _ ?_ ?_⟩
    · simp only [candidates,List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨B i,mem hi,rfl⟩))
    · intro k h a
      exact lt_of_le_of_lt (L k h a) (by linarith)
    exact fun j h a => (high ⟨j,h,a⟩).elim
  by_cases high : ∃ j ∈ ls, x < A j
  · obtain ⟨j,hj,aj,uj⟩ := greatest ls (fun t => -A t) (fun t => x < A t) high
    refine ⟨B j - 1,?_,pick _ ?_ ?_⟩
    · simp only [candidates,List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨B j,mem hj,rfl⟩)))
    · exact fun i h a => (low ⟨i,h,a⟩).elim
    intro k h a
    exact lt_of_lt_of_le (by linarith) (le hj h (neg_le_neg_iff.mp (uj k h a)))
  refine ⟨0,by simp [candidates],pick _ ?_ ?_⟩
  · exact fun i h a => (low ⟨i,h,a⟩).elim
  exact fun j h a => (high ⟨j,h,a⟩).elim

end Bloom.Checking.Sampling

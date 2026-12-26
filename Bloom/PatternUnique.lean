import Bloom.PatternCuts

namespace Bloom.Pattern
variable {n : Nat}

def faces (n : Nat) := (List.finRange (n+17)).map face

theorem face_count (n : Nat) :
    (faces n).length = n+17 ∧ (faces n).Nodup ∧ ∀ f, f ∈ faces n := by
  refine ⟨by simp [faces],?_,fun f => List.mem_map.mpr ⟨number f,List.mem_finRange _,face_number _⟩⟩
  apply List.pairwise_map.mpr
  apply (List.nodup_finRange (n+17)).imp
  intro i j ne e
  exact ne (by simpa using congrArg number e)

set_option maxRecDepth 4000 in
theorem fixed_nodup (k : Nat) : (fixed (k+1)).Nodup := by
  exact of_decide_eq_true rfl

private def check (v : Triple n) :=
  match v.2.2 with
  | some (.inr _) => v.2.1 == W
  | _ => true

private theorem fixed_row {v : Triple n} (h : v ∈ fixed n) (i : Fin n) :
    v ≠ rowC i ∧ v ≠ rowW i := by
  have all : (fixed n).all check = true := by cases n <;> rfl
  have p := List.all_eq_true.mp all v h
  constructor <;> intro e <;> rw [e] at p <;>
    simp [check,rowC,rowW,panel,F_ne_W] at p

theorem vertices_nodup (n : Nat) (pos : 0 < n) : (vertices n).Nodup := by
  have c : ((List.finRange n).map rowC).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange n).imp
    simp [rowC,panel]; grind
  have w : ((List.finRange n).map rowW).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange n).imp
    simp [rowW,panel]; grind
  have r : (fixed n).Nodup := by cases n; contradiction; exact fixed_nodup _
  rw [vertices,List.nodup_append,List.nodup_append]
  refine ⟨⟨r,c,?_⟩,w,?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (fixed_row hx i).1
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with h|h
    · exact (fixed_row h i).2
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      simp [rowC,rowW,W,label]

end Bloom.Pattern

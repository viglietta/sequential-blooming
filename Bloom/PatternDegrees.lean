import Bloom.PatternIncidence

namespace Bloom.Pattern
open Trace (Flag)
variable {n : Nat}

theorem simple {v : Triple n} (p : v ∈ vertices n) (pos : 0 < n) : (corners v).Nodup := by
  simp only [vertices,List.mem_append,List.mem_map] at p
  rcases p with (h | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩
  · have q : (fixed n).all (fun x => decide (corners x).Nodup) = true := by
      cases n with
      | zero => contradiction
      | succ k => rfl
    exact of_decide_eq_true ((List.all_eq_true.mp q) _ h)
  all_goals
    have u : F i.val (Nat.le_of_lt i.isLt) ≠ panel i := by rw [←F_succ,Ne,F_eq]; omega
    simp [corners,rowC,rowW,u,Ne.symm (F_ne_C _ _),Ne.symm (F_ne_W _ _),label,panel,W] at *

def countAt (n r : Nat) := (vertices n).countP (fun v => cutDegree v == r)

theorem fixed_degree (k r : Nat) :
    (fixed (k+1)).countP (fun v => cutDegree v == r) =
      (fixedInc (k+1)).countP (fun xs => 3-xs.length == r) := by
  rw [←fixed_check,List.countP_map]; rfl

theorem six_and_four (n : Nat) (pos : 0 < n) :
    countAt n 1 = 6 ∧ countAt n 3 = 4 ∧ countAt n 2 = 2*n+20 := by
  cases n with
  | zero => contradiction
  | succ k =>
    have e (r : Nat) : countAt (k+1) r =
        (fixedInc (k+1)).countP (fun xs => 3-xs.length == r) +
          (if r = 2 then 2*k+1 else 0) + (if r = 1 then 1 else 0) := by
      unfold countAt vertices
      rw [List.countP_append,List.countP_append,fixed_degree,List.countP_map,List.countP_map]
      have a : (List.finRange (k+1)).countP ((fun v => cutDegree v == r) ∘ rowC) =
          if r = 2 then k+1 else 0 := by
        split
        · subst r
          refine Eq.trans (List.countP_eq_length.mpr ?_) List.length_finRange
          intros; simp [cutDegree,incident_C]
        · apply List.countP_eq_zero.mpr
          intros; simp [cutDegree,incident_C]; omega
      rw [a,List.finRange_succ_last,List.countP_append,List.countP_map]
      have b : (List.finRange k).countP
          (((fun v => cutDegree v == r) ∘ rowW) ∘ Fin.castSucc) =
          if r = 2 then k else 0 := by
        split
        · subst r
          refine Eq.trans (List.countP_eq_length.mpr ?_) List.length_finRange
          intro i _
          simp [cutDegree,incident_W,Nat.ne_of_lt i.isLt]
        · apply List.countP_eq_zero.mpr
          intro i _
          simp [cutDegree,incident_W,Nat.ne_of_lt i.isLt]; omega
      rw [b]
      simp [List.countP_cons,cutDegree,incident_W]
      grind
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    change countAt _ 1 = 5 + 0 + 1 at e1
    change countAt _ 3 = 4 + 0 + 0 at e3
    change countAt _ 2 = 21 + (2*k+1) + 0 at e2
    exact ⟨e1,e3,by omega⟩

def sees (h : Hinge n) (v : Triple n) := decide (h ∈ incident v)

private theorem one (i : Fin n) (p : Fin n → Bool) (eq : ∀ j, p j = true ↔ i = j) :
    (List.finRange n).countP p = 1 := by
  have h := (List.nodup_finRange n).count (a := i)
  rw [ite_eq_left (List.mem_finRange _),List.count_eq_countP] at h
  rw [← h]
  apply List.countP_congr
  intro j _
  rw [eq]; simp only [beq_iff_eq]; first | exact Iff.rfl | exact eq_comm

set_option maxRecDepth 4000 in
theorem endpoints (k : Nat) (h : Hinge (k+1)) :
    (vertices (k+1)).countP (sees h) = 2 := by
  have e : (fixed (k+1)).countP (sees h) =
      (fixedInc (k+1)).countP (fun xs => decide (h ∈ xs)) := by
    rw [←fixed_check,List.countP_map]; rfl
  rw [vertices,List.countP_append,List.countP_append,e,List.countP_map,List.countP_map]
  cases h with
  | inr i =>
    rw [one i _ (by intro j; simp [sees,incident_C]),
        one i _ (by intro j; simp [sees,incident_W])]
    rfl
  | inl s =>
    have q : (List.finRange (k+1)).countP (sees (.inl s) ∘ rowC) = 0 :=
      List.countP_eq_zero.mpr (by intro i _; simp [sees,incident_C])
    rw [q]
    by_cases g : s = .guard
    · subst s
      rw [one (Fin.last k) _ (by intro j; simp [sees,incident_W,Fin.ext_iff]; grind)]
      rfl
    · have r : (List.finRange (k+1)).countP (sees (.inl s) ∘ rowW) = 0 :=
        List.countP_eq_zero.mpr (by intro i _; simp [sees,incident_W,g])
      rw [r]
      cases s <;> first | contradiction | rfl

end Bloom.Pattern

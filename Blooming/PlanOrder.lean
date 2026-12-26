import Blooming.PlanCompact

namespace Bloom.Plan
open Logic Route Pattern
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)
    (f : Word m) (i : A) (a : A → Bool)

omit [DecidableEq A] in
theorem count_changes (s : Trace.Settings) (x y : State m A) (r : Fin (N t+16)) :
    (changes t s x y).count r = if Route.set t s x r = Route.set t s y r then 0 else 1 := by
  by_cases e : Route.set t s x r = Route.set t s y r
  · rw [ite_eq_left e,List.count_eq_zero]; simp [changes,diff,e]
  rw [ite_eq_right e]
  apply List.count_eq_one_of_mem
  · exact List.Nodup.filter _ (List.nodup_finRange _)
  simp [changes,diff,e]

omit [DecidableEq A] in
theorem flag_tally (j : Trace.Flag) :
    ((pre ++ arrive ++ depart ++ post).map (flag t)).count (flag t j) = 1 := by
  have k (y : Trace.Flag) (l : List Trace.Flag) :
      (l.map (flag t)).count (flag t y) = l.count y := by
    induction l with
    | nil => rfl
    | cons v l ih => simp [List.count_cons,ih]
  rw [k]
  cases j <;> rfl

theorem plan_perm (off : a i = false) :
    (order t f i a).Perm (coord t .z :: List.finRange _) := by
  apply List.perm_iff_count.mpr
  intro j
  have one : (List.finRange (N t+16)).count j = 1 :=
    List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange j)
  simp only [order,List.count_append,count_changes,List.count_cons,one]
  rcases cover t j with ⟨r,rfl⟩|⟨v,rfl⟩
  · have g := flag_tally t r
    simp only [List.map_append,List.count_append] at g
    simp [Route.set]; omega

  · have z (l : List Trace.Flag) : (l.map (flag t)).count (coord t v) = 0 := by
      simp [List.count_eq_zero]
    simp only [z]
    cases v with
    | X k => cases q : encode f k <;> simp [Route.set,loaded,target,Logic.put,value,
        physical,foldedBits,flatBits,view,assemble,folded,flat,q]
    | Y k => cases q : encode f k <;> simp [Route.set,loaded,target,Logic.put,value,
        physical,foldedBits,flatBits,view,assemble,folded,flat,q]
    | z => simp [Route.set,loaded,target,Logic.put,value,physical,foldedBits,flatBits,view,assemble,folded,flat]
    | aux j =>
      by_cases b : j = i
      · subst j
        simp [Route.set,loaded,target,Logic.put,value,physical,Spare.keep,off,
          foldedBits,flatBits,view,assemble,folded,flat]
      cases v : a j <;> simp [Route.set,loaded,target,Logic.put,value,physical,Spare.keep,b,Ne.symm b,v,
          foldedBits,flatBits,view,assemble,folded,flat]

theorem instruction_count (off : a i = false) : (order t f i a).length = N t+17 := by
  rw [(plan_perm t f i a off).length_eq,List.length_cons,List.length_finRange]

end Bloom.Plan

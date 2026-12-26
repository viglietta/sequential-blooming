import Blooming.ExampleCounts

namespace Bloom.Compact.Example
open Logic (Word)
open SingleCut.Marked (incoming inflow valid)
variable {n : Nat}

variable (x y : Word n)
abbrev hingeCount := hinges (parallel n) (orient x) (orient y)
noncomputable abbrev emitted : List (Fin (hingeCount x y)) := instructions (parallel n) (orient x) (orient y)
noncomputable abbrev pause := fraction (parallel n) (orient x) (orient y)
noncomputable abbrev index : Fin (hingeCount x y) := selector (parallel n) (orient x) (orient y)

theorem data_size : Logic.N (register x y) = 38*n + 16 := by
  rw [register,data_count,size]
  omega

theorem hinge_size : hingeCount x y = 38*n + 32 := by
  rw [hingeCount,hinge_count,size]
  omega

theorem instruction_count : (emitted x y).length = 38*n + 33 := by
  have p := final_prepared _ _ _ (good x) (good y)
  exact (Plan.instruction_count _ _ _ _ p.off).trans (by rw [data_size x y])

theorem permutation :
    (emitted x y).Perm (index x y :: List.finRange (hingeCount x y)) := by
  have p := final_prepared _ _ _ (good x) (good y)
  exact Plan.plan_perm _ _ _ _ p.off

theorem multiplicity (i : Fin (hingeCount x y)) :
    (emitted x y).count i = if i = index x y then 2 else 1 := by
  have one : (List.finRange (hingeCount x y)).count i = 1 :=
    List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange i)
  rw [(permutation x y).count_eq,List.count_cons,one]
  by_cases h : i = index x y
  · simp [h]
  · simp [h,Ne.symm h]

theorem index_slot {m : Nat} {A : Type} [DecidableEq A] (t : Logic.Test m A) :
    (Pattern.coord t .z).val = 2*m := by
  change (Pattern.slots t).idxOf .z = _
  simp [Pattern.slots,List.append_assoc,List.idxOf_append,Pattern.pairs_length]

theorem index_value : (index x y).val = 6*n + 4 := by
  rw [index,selector,index_slot]
  omega

theorem interior : 0 < (pause x y : ℝ) ∧ (pause x y : ℝ) < 1 :=
  fraction_ok _ _ _ (good x) (good y)

theorem ready : Spare.Shortcut (register x y) (stop (orient y)) :=
  shortcut _ _ _ (good x) (good y)

end Bloom.Compact.Example

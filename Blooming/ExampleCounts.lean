import Blooming.ExampleGraph
import Blooming.PlanOrder

namespace Bloom.Compact.Example
open Logic (Word)
open SingleCut.Marked (incoming inflow valid)
variable {n : Nat}

abbrev Orientation (n : Nat) := {u : Word (3*n) // valid (parallel n) u}
def choices (n : Nat) : Word n ≃ Orientation n where
  toFun x := ⟨orient x,good x⟩
  invFun y := heads y.1
  left_inv := recover
  right_inv y := Subtype.ext (unique _ y.2)

theorem orientations (n : Nat) : Nat.card (Orientation n) = 2^n := by
  rw [← Nat.card_congr (choices n),Word,Nat.card_fun,Nat.card_fin]
  simp

def accepted (p : Orientation n × Orientation n) :=
  Puzzle (test (parallel n) p.1.val p.2.val)

theorem diagonal (p : Orientation n × Orientation n) : accepted p ↔ p.1 = p.2 := by
  rw [accepted,← reach_iff _ _ _ p.1.property p.2.property,reach]
  exact Subtype.val_inj

def acceptedEquiv (n : Nat) :
    Orientation n ≃ {p : Orientation n × Orientation n // accepted p} where
  toFun x := ⟨(x,x),(diagonal _).mpr rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((diagonal _).mp p.2))

theorem classification (n : Nat) :
    Nat.card {p : Orientation n × Orientation n // accepted p} = 2^n ∧
    Nat.card {p : Orientation n × Orientation n // ¬ accepted p} = 4^n - 2^n := by
  have goodPairs := (Nat.card_congr (acceptedEquiv n)).symm.trans (orientations n)
  refine ⟨goodPairs,?_⟩
  classical
  let _ := Fintype.ofFinite (Orientation n)
  have count : Fintype.card (Orientation n) = 2^n := by
    simpa only [Nat.card_eq_fintype_card] using orientations n
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl, Fintype.card_prod,
    count,← Nat.card_eq_fintype_card,goodPairs,← mul_pow]
  rfl

theorem fixed {x y : Word (3*n)} {l : Nat}
    (p : Count (reversal (parallel n)) (fun _ _ => 1) x y l) :
    x = y ∧ l = 0 := by
  cases p with
  | stay => exact ⟨rfl,rfl⟩
  | step e => exact False.elim (isolated e)

variable (x y : Word n)
abbrev register := test (parallel n) (orient x) (orient y)

theorem puzzle : Puzzle (register x y) ↔ x = y := by
  rw [register,← reach_iff _ _ _ (good x) (good y),reach]
  exact ⟨fun e => by simpa using congrArg heads e,congrArg orient⟩

theorem feasible (k : Nat) :
    Logic.FeasibleCount (register x y) k ↔ x = y ∧ 3 ≤ k ∧ k%2 = 1 := by
  rw [register,spectrum _ _ _ (good x) (good y)]
  constructor
  · rintro ⟨⟨d,p,v⟩,odd⟩
    have eq := (fixed p).1
    exact ⟨by simpa using congrArg heads eq,by omega,odd⟩
  rintro ⟨rfl,v,odd⟩
  exact ⟨⟨0,.stay _,by omega⟩,odd⟩

end Bloom.Compact.Example

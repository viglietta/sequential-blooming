import Blooming.RealSpaceLiterals

namespace Bloom.Search.RealSpace.Budget
open Complexity Bridge

def waitFor (f : Word → Word) : Nat → Word → Option Bool
  | 0, _ => none
  | k+1, v =>
    match f v with
    | true :: b :: _ => some b
    | w => waitFor f k w

private def words : Nat → List Word
  | 0 => [[]]
  | k+1 => [] :: ((words k).map (false :: ·) ++ (words k).map (true :: ·))

private theorem words_length (k : Nat) : (words k).length + 1 = 2^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [words,List.length_cons,List.length_append,List.length_map,List.length_map,
      pow_succ,← ih]
    omega

private theorem mem_words {w : Word} {k : Nat} (h : w.length ≤ k) : w ∈ words k := by
  induction k generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [this,words]
  | succ k ih =>
    cases w with
    | nil => exact List.mem_cons_self
    | cons b w =>
      have a := ih (w:=w) (by simpa using h)
      cases b <;> simp [words,a]

private def Last (f : Word → Word) (b : Bool) (w : Word) (k : Nat) :=
  ∀ j, waitFor f j w = if k ≤ j then some b else none

private theorem trace_times {f : Word → Word} {p : Nat} {x : Word} {b : Bool}
    (tr : Cycle.Trace f p x b) :
    ∃ k, Last f b x k ∧ 0 < k ∧
      ∀ i < k, ∃ y : Word, y.length ≤ p ∧ Last f b y (i+1) := by
  induction tr with
  | @finish x b h e =>
    have u : Last f b (false::x) 1 := by
      intro j
      cases j <;> simp [waitFor,e]
    refine ⟨1,u,by decide,?_⟩
    intro i hi
    rw [show i = 0 by omega]
    exact ⟨_,h,u⟩
  | @next x y b h e _ ih =>
    obtain ⟨k,u,l,ok⟩ := ih
    have v : Last f b (false::x) (k+1) := by
      intro j
      cases j
      · simp [waitFor]
      next j => simp only [waitFor,e,u j,Nat.add_le_add_iff_right]
    refine ⟨_,v,by omega,?_⟩
    intro i hi
    by_cases eq : i = k
    · subst i;exact ⟨_,h,v⟩
    exact ok i (by omega)

private theorem timer {f : Word → Word} {w : Word} {b : Bool} {i j : Nat}
    (p : Last f b w i) (q : Last f b w j) : i = j := by
  have a := (p i).symm.trans (q i)
  have d := (q j).symm.trans (p j)
  simp at a d
  omega

theorem run_trace {f : Word → Word} {p : Nat} {x : Word} {b : Bool}
    (tr : Cycle.Trace f p x b) : waitFor f (2^(p+1)) x = some b := by
  obtain ⟨k,u,_,seen⟩ := trace_times tr
  choose w m v using fun i : Fin k => seen i.val i.isLt
  have inj : Function.Injective w := by
    intro i j e
    have ai := v i
    rw [e] at ai
    exact Fin.ext (Nat.succ.inj (timer ai (v j)))
  have nd := (List.nodup_finRange k).map inj
  have le : ((List.finRange k).map w).length ≤ (words p).length := by
    apply nd.length_le_of_subset
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact mem_words (m i)
  rw [List.length_map,List.length_finRange] at le
  rw [u,ite_eq_left (by have := words_length p;omega)]

end Bloom.Search.RealSpace.Budget

import Blooming.DetourCircuit

namespace Bloom.Signed.Detour
open MachineGraph
open SingleCut (Instance)
open Logic (Word)
variable {n k : Nat}

open SingleCut (Reach)

theorem simple {X : Type} {P : X → X → Prop} {x y : X} (p : Reach P x y) :
    ∃ xs : List X, xs.Nodup ∧ x ∈ xs ∧
      ∀ z ∈ xs, ∃ j, Count P (fun _ _ => 1) z y j ∧ j < xs.length := by
  classical
  induction p with
  | refl x =>
    refine ⟨[x],by simp,by simp,?_⟩
    intro z h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨0,.stay _,by simp⟩
  | @step a b c e _ ih =>
    obtain ⟨xs,nd,h,all⟩ := ih
    by_cases mem : a ∈ xs
    · exact ⟨xs,nd,mem,all⟩
    refine ⟨a::xs,List.nodup_cons.mpr ⟨mem,nd⟩,by simp,?_⟩
    intro z hz
    rw [List.length_cons]
    rcases List.mem_cons.mp hz with rfl|m
    · obtain ⟨j,u,d⟩ := all b h
      exact ⟨1+j,.step e u,by omega⟩
    · obtain ⟨j,u,d⟩ := all z m
      exact ⟨j,u,by omega⟩

variable (I : Instance n)
theorem short (p : I.canReverse) : ∃ d, Flips I d ∧ d < 2^n := by
  obtain ⟨y,w,h⟩ := p
  obtain ⟨xs,nd,mem,all⟩ := simple w
  obtain ⟨j,path,lt⟩ := all I.start mem
  have sub : xs.map Long.num ⊆ List.range (2^n) := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (Long.num_lt a)
  have nd' : (xs.map Long.num).Nodup := nd.map (fun _ _ e => Long.injective e)
  have len := List.Subperm.length_le (List.subperm_of_subset nd' sub)
  rw [List.length_map,List.length_range] at len
  exact ⟨j,⟨y,path,h⟩,by omega⟩

theorem reverse_of_flips {a : Nat} (p : Flips I a) : I.canReverse :=
  (reverse_iff I).mpr (enter I p).walk

include I in
theorem positive : 0 < n := Nat.zero_lt_of_lt I.marked.isLt

theorem power_odd {a : Nat} (h : 0 < a) : (2^a+1)%2 = 1 := by
  cases a with
  | zero => contradiction
  | succ a => rw [Nat.pow_succ];omega

theorem yes (k : Nat) (p : I.canReverse) :
    Logic.FeasibleCount (register I k) (2^n+1) := by
  obtain ⟨j,h,m⟩ := short I p
  exact (spectrum I k _).mpr ⟨.inl ⟨j,h,by omega⟩,power_odd (positive I)⟩

theorem no (p : ¬ I.canReverse) (k r : Nat) :
    Logic.FeasibleCount (register I k) r ↔ 2^k+1 ≤ r ∧ r%2=1 := by
  rw [spectrum]
  have e : ¬∃ d, Flips I d ∧ d+2 ≤ r := by
    rintro ⟨_,q,_⟩
    exact p (reverse_of_flips I q)
  simp [e]

theorem gap : Logic.FeasibleCount (register I (3*n)) (2^(3*n)+1) ∧
    (I.canReverse ↔ Logic.FeasibleCount (register I (3*n)) (2^n+1)) ∧
    (¬ I.canReverse → ∀ r, Logic.FeasibleCount (register I (3*n)) r → 2^(3*n)+1 ≤ r) := by
  have pos := positive I
  refine ⟨(spectrum I _ _).mpr ⟨.inr (le_refl _),power_odd (by omega)⟩,
    ⟨yes I _,?_⟩,fun h r q => ((no I h _ _).mp q).1⟩
  intro q
  by_contra h
  have le := ((no I h _ _).mp q).1
  have lt : 2^n < (2:Nat)^(3*n) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

end Bloom.Signed.Detour

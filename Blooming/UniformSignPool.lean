import Blooming.UniformSignTemplate

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits

namespace Tree

variable {A : Type}
def parts : Tree A → List (Tree A)
  | t@(.lit _) | t@(.root _) | t@(.hole ..) => [t]
  | t@(.inv x) | t@(.sign x) | t@(.scale _ x) => t :: parts x
  | t@(.add x y) | t@(.sub x y) | t@(.mul x y) => t :: (parts x ++ parts y)
  | t@(.pick x y z) => t :: (parts x ++ parts y ++ parts z)
  | t@(.choose w x y z) => t :: (parts w ++ parts x ++ parts y ++ parts z)

theorem mem_parts (t : Tree A) : t ∈ t.parts := by cases t <;> simp [parts]

theorem down_mem (a : A) (p : Port) (x : Tree A) :
    down a x p ∈ x.parts ∨ down a x p = .lit a := by
  cases x <;> cases p <;> simp only [down,parts,List.mem_cons,List.mem_append]
  all_goals grind [mem_parts]

theorem subparts {t u x : Tree A} (h : u ∈ t.parts) (e : x ∈ u.parts) : x ∈ t.parts := by
  induction t <;> simp only [parts,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h ⊢
  all_goals rcases h with rfl|h
  all_goals try simpa only [parts,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] using e
  all_goals grind

def clear : Term → Prop
  | .root _ => False
  | .inv x | .sign x | .scale _ x => clear x
  | .add x y | .sub x y | .mul x y => clear x ∧ clear y
  | .pick x y z => clear x ∧ clear y ∧ clear z
  | .choose w x y z => clear w ∧ clear x ∧ clear y ∧ clear z
  | _ => True

theorem clear_down {t : Term} (h : clear t) (p : Port) : clear (down 0 t p) := by
  cases t <;> cases p <;> simp only [clear,down] at h ⊢ <;> tauto

theorem clear_root {t : Term} (h : clear t) : markRoot t.head = none := by
  cases t <;> first | rfl | exact False.elim h

end Tree

def pool : Set (Tree Stamp) :=
  (Set.range Tree.lit) ∪
    ⋃ (e : Env Stamp) (r : Role) (s : Kind Stamp), {t | t ∈ (templ e r s).parts}

theorem pool_finite : pool.Finite :=
  (Set.finite_range _).union (Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    Set.finite_iUnion fun _ => List.finite_toSet _)

noncomputable instance : Fintype pool := pool_finite.fintype

theorem pool_template (e : Env Stamp) (r : Role) (s : Kind Stamp) :
    templ e r s ∈ pool := by
  right
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
  exact ⟨e,r,s,Tree.mem_parts _⟩

theorem pool_down {t : Tree Stamp} (a : Stamp) (p : Port) (h : t ∈ pool) :
    Tree.down a t p ∈ pool := by
  rcases Tree.down_mem a p t with m|m
  · rcases h with ⟨v,rfl⟩|h
    · exact Or.inl ⟨a,rfl⟩
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq] at h
    obtain ⟨e,r,s,h⟩ := h
    right
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    exact ⟨e,r,s,Tree.subparts h m⟩
  exact Or.inl ⟨_,m.symm⟩

end Bloom.Search.RealSpace.Radical.Uniform

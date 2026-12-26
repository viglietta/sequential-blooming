import Blooming.PanelOuter
import Blooming.RealizeCore

namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

open Trace (Flag)
def beyond : List (Option Flag) :=
  [none,some .A,some .a,some .B,some .b,some .P,some .D,some .d,
    some .E,some .G,some .Z,some .R]

def light : List Nat := [4,6,22,28,29]

theorem outside_kind {f : Fin (n+17)} (u : exterior f) (e : f ≠ endFace n) :
    ∃ j ∈ beyond, number (j.map Sum.inl) = f := by
  obtain ⟨g,rfl⟩ : ∃ g : Face n, number g = f := ⟨_,number_face f⟩
  rcases g with _|⟨j|i⟩
  · exact ⟨none,by decide,rfl⟩
  · by_cases ht : some j ∈ beyond
    · exact ⟨_,ht,rfl⟩
    have g : j = .guard ∨ j = .V ∨ j = .C ∨ j = .Q ∨ j = .T := by
      cases j <;> simp_all [beyond]
    rcases g with rfl|rfl|rfl|rfl|rfl
    · exact (u.1 (.inr rfl)).elim
    · exact (u.2.1 rfl).elim
    · exact (u.2.2 rfl).elim
    · exact (u.1 (.inl ⟨0,Nat.zero_le _,rfl⟩)).elim
    · exact (e rfl).elim
  exact (u.1 (.inl ⟨_,i.isLt,rfl⟩)).elim

def loose (g : Face n) : Prop := g = W ∨ ∃ i, g = panel i

theorem mem_loose {f : Face n} (h : member (number f)) (off : number f ≠ base n) : loose f := by
  have inj : Function.Injective (number (n:=n)) := fun x y t => by
    simpa using congrArg face t
  rcases h with ⟨j,p,r⟩|r
  · cases j with
    | zero => exact (off r).elim
    | succ k => exact .inr ⟨⟨k,p⟩,inj r⟩
  exact .inl (inj r)

theorem panel_corners {v : Triple n} {g : Face n} (h : v ∈ vertices n) (m : loose g)
    (z : g ∈ corners v) :
    (∃ i ∈ light, v = core n ⟨i%30,Nat.mod_lt _ (by decide)⟩) ∨
    (∃ i, v = rowC i ∨ v = rowW i) := by
  rw [vertices] at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      change Fin 30 at i
      left
      refine ⟨i.val,?_,congrArg (core n) (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)⟩
      change g ∈ corners (core n i) at z
      rcases m with rfl|⟨j,rfl⟩ <;> fin_cases i <;>
        first | decide | simp [core,Pattern.fixed,corners,panel,W,label,I,H] at z
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact .inr ⟨i,.inl rfl⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact .inr ⟨i,.inr rfl⟩

def rim (j : Option Flag) :=
    (List.range 29).filter (fun i => decide (j ∈ record 1 i))

theorem outer_corners {v : Triple n} {j : Option Flag} (a : j ∈ beyond)
    (h : v ∈ vertices n) (z : j.map Sum.inl ∈ corners v) :
    ∃ i ∈ rim j, v = core n ⟨i%30,Nat.mod_lt _ (by decide)⟩ := by
  have skip : j ≠ some .C ∧ j ≠ some .guard ∧ j ≠ some .Q := by
    unfold beyond at a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have u (k : Nat) (b : k ≤ n) : j.map Sum.inl ≠ F k b := by
    cases k
    · cases j <;> simp_all [label]
    cases j <;> simp [F,panel]
  have w : (j.map Sum.inl : Face n) ≠ W ∧ j.map Sum.inl ≠ (label .C : Face n) := by
    cases j <;> simp_all [W,label]
  have p (i : Fin n) : j.map Sum.inl ≠ panel i := by cases j <;> simp [panel]
  rw [vertices] at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      change Fin 30 at i
      change j.map Sum.inl ∈ corners (core n i) at z
      have t : i.val < 29 := by
        by_contra! b
        have e : i = 29 := Fin.ext (by change i.val = 29;omega)
        rw [e] at z
        simp [core,Pattern.fixed,corners,u,w] at z
      refine ⟨i.val,List.mem_filter.mpr ⟨List.mem_range.mpr t,decide_eq_true ?_⟩,
        congrArg (core n) (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)⟩
      have m : j ∈ (corners (core n i)).map eraseData := by
        exact List.mem_map.mpr ⟨_,z,by cases j <;> rfl⟩
      have r : (corners (core n i)).map eraseData = record 1 i.val := by
        fin_cases i <;> first | rfl | contradiction
      rwa [← r]
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [rowC,corners,w,u,p] at z
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp [rowW,corners,w,u,p] at z

theorem clear_of_list {T : Plan.Table d}
    (h : ∀ j ∈ beyond, Opposed T s (j.map Sum.inl)) : Other d s := by
  intro p q m e u k
  obtain ⟨j,r,g⟩ := outside_kind u k
  exact (h j r).miss p q m e g

end
end Bloom.Spatial.Panel.Strip

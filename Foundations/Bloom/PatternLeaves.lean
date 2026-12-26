import Bloom.PatternLabels

namespace Bloom.Pattern
open Trace (Flag)
variable {n : Nat}

def next (m : Nat) (_p : m ≤ n) : Hinge n :=
  if h : m < n then .inr ⟨m,h⟩ else .inl .guard

@[simp] theorem parent_next (m : Nat) (p : m ≤ n) : parent (next m p) = F m p := by
  unfold next
  split
  · rfl
  · have : m = n := by omega
    subst m; rfl

def extra : Face n → List (Hinge n)
  | some (.inl .Q) => [next 0 (by omega)]
  | some (.inr i) => [next (i.val+1) i.isLt]
  | _ => []

@[simp] theorem extra_F (m : Nat) (p : m ≤ n) : extra (F m p) = [next m p] := by
  cases m <;> rfl

private theorem extra_parent (f : Face n) (h : Hinge n) (e : h ∈ extra f) :
    parent h = f := by
  rcases f with _|s
  · contradiction
  rcases s with s|i
  · cases s <;> try contradiction
    obtain rfl := List.mem_singleton.mp e
    exact parent_next 0 _
  · obtain rfl := List.mem_singleton.mp e
    exact parent_next (i.val+1) i.isLt

def fixedKids : Option Flag → List Flag
  | none => [.A,.B,.D,.P,.Z]
  | some .A => [.G]
  | some .G => [.a]
  | some .B => [.b,.E]
  | some .D => [.d]
  | some .P => [.R]
  | some .R => [.C]
  | some .C => [.V,.T]
  | some .V => [.Q]
  | _ => []

private theorem kids_ok (x : Option Flag) (s : Flag) :
    s ∈ fixedKids x ↔ s ≠ .guard ∧ parentFlag s = x := by
  cases x with
  | none => cases s <;> decide
  | some y => cases y <;> cases s <;> decide

def fixedPart : Face n → List (Hinge n)
  | none => (fixedKids none).map Sum.inl
  | some (.inl s) => (fixedKids (some s)).map Sum.inl
  | some (.inr _) => []

theorem fixed_eq (f : Face n) (s : Flag) :
    Sum.inl s ∈ fixedPart f ↔ s ≠ .guard ∧ parent (.inl s) = f := by
  rcases f with _ | (r|i)
  · simp only [fixedPart,List.mem_map,Sum.inl.injEq,exists_eq_right,kids_ok]
    by_cases e : s = .guard <;> simp [e,parent]
  · simp only [fixedPart,List.mem_map,Sum.inl.injEq,exists_eq_right,kids_ok]
    by_cases e : s = .guard
    · simp [e]
    · cases p : parentFlag s <;> simp [parent,e,p]
  · by_cases e : s = .guard
    · simp [fixedPart,e]
    · cases p : parentFlag s <;> simp [parent,e,p,fixedPart]

def children (f : Face n) := fixedPart f ++ extra f

theorem child_iff (f : Face n) (h : Hinge n) : h ∈ children f ↔ parent h = f := by
  rw [children,List.mem_append]
  constructor
  · rintro (e|e)
    · cases h with
      | inl s => exact ((fixed_eq _ _).mp e).2
      | inr i => rcases f with _|(_|_) <;> simp [fixedPart] at e
    · exact extra_parent f h e
  · rintro rfl
    rcases h with s|i
    · by_cases e : s = .guard
      · subst s
        right
        change _ ∈ extra (F n (Nat.le_refl _))
        rw [extra_F]
        simp [next]
      · exact .inl ((fixed_eq _ _).mpr ⟨e,rfl⟩)
    · right
      rw [parent,extra_F]
      simp [next]

theorem children_nodup (f : Face n) : (children f).Nodup := by
  rcases f with _ | (s | i)
  · simp [children,fixedPart,fixedKids,extra]
  · cases s <;> simp [children,fixedPart,fixedKids,extra]
  · simp [children,fixedPart,extra]

def Leaf {m : Nat} (t : Tree m) (v : Fin (m+1)) :=
  (v = 0 ∧ ∃ j, t.parent j = v ∧ ∀ k, t.parent k = v → k = j) ∨
  (v ≠ 0 ∧ ∀ j, t.parent j ≠ v)

theorem leaf_iff (f : Face n) : Leaf (tree n) (number f) ↔ f ≠ H ∧ children f = [] := by
  have e : number f ≠ 0 ↔ f ≠ H := by
    cases f
    · simp [number,H]
    · simp [number,H]; intro h; have p := congrArg Fin.val h; simp at p
  have root : ¬ (number f = 0 ∧ ∃ j, (tree n).parent j = number f ∧
      ∀ k, (tree n).parent k = number f → k = j) := by
    rintro ⟨u,j,_,q⟩
    rw [u] at q
    have g := q (idx (.inl .A)) (by rw [tree_parent]; rfl)
    have h := q (idx (.inl .B)) (by rw [tree_parent]; rfl)
    have neq := idx_eq.mp (g.trans h.symm)
    cases neq
  rw [Leaf,or_iff_right root,e]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    exact h (idx j) (by rw [tree_parent,(child_iff _ _).mp hj])
  · intro h j p
    have q : parent (readIdx j) = f := by
      change number (parent (readIdx j)) = number f at p
      simpa using congrArg face p
    have m := (child_iff _ _).mpr q
    simp [h] at m

def leaves (n : Nat) : List (Face n) :=
  [label .a,label .b,label .d,label .E,label .Z,label .T,W]

theorem seven (n : Nat) :
    (leaves n).Nodup ∧ (leaves n).length = 7 ∧
    ∀ f, Leaf (tree n) (number f) ↔ f ∈ leaves n := by
  refine ⟨by simp [leaves,label,W],rfl,?_⟩
  intro f
  rw [leaf_iff]
  rcases f with _| (s | i)
  · simp [H,leaves,label,W]
  · cases s <;> simp [children,fixedPart,fixedKids,extra,H,leaves,label,W]
  · simp [children,fixedPart,extra,leaves,label,W]

def degree (f : Face n) := (children f).length + if f = H then 0 else 1

theorem branches (f : Face n) : 3 ≤ degree f ↔ f = H ∨ f = label .B ∨ f = label .C := by
  rcases f with _ | (s|i)
  · simp [degree,H,children,fixedPart,fixedKids,extra]
  · cases s <;> simp [degree,H,children,fixedPart,fixedKids,extra,label]
  · simp [degree,H,children,fixedPart,extra,label]

end Bloom.Pattern

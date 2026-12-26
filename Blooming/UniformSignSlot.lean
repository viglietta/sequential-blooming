import Blooming.UniformSignPool

namespace Bloom.Search.RealSpace.Radical.Uniform
open Bits

def stampable (t : Term) := ∀ i, t.map (stamp i) ∈ pool

inductive Slot
  | fresh (r : Role)
  | pending (t : Term) (safe : stampable t) (solid : t.head ≠ .hole) (clean : Tree.clear t)

abbrev Digit := Role ⊕ pool

def slotDigit (i : Nat) : Slot → Digit
  | .fresh r => .inl r
  | .pending _ h _ _ => .inr ⟨_,h i⟩

def patch (q : ℚ) (x : Term) : Slot → Term
  | .fresh r => templ (ground q x.head) r x.head
  | .pending t .. => t

def draw (q : ℚ) (x : Term) (s : Slot) := (patch q x s).fill (attach q x)
theorem draw_fresh (q : ℚ) (x : Term) (r : Role) : draw q x (.fresh r) = render q x r :=
  template_ok q x r

theorem patch_safe (q : ℚ) (x : Term) (s : Slot) : stampable (patch q x s) := by
  cases s with
  | fresh r =>
    intro i
    rw [patch,templ_map]
    exact pool_template _ _ _
  | pending _ h _ _ => exact h

theorem patch_solid (q : ℚ) (x : Term) (s : Slot) : (patch q x s).head ≠ .hole := by
  cases s with
  | fresh r => exact templ_solid _ _ _
  | pending _ _ h _ => exact h

theorem templ_safe (e : Env ℚ) (r : Role) (k : Kind ℚ) :
    Tree.clear (templ e r k) ∨ ∃ a, templ e r k = .root a ∧ k = .root a := by
  cases r <;> cases k <;> simp only [templ,here] <;>
    (try split) <;> simp [Tree.clear]

theorem patch_clear (q : ℚ) (x : Term) (s : Slot) (p : Port) :
    Tree.clear (Tree.down 0 (patch q x s) p) := by
  cases s with
  | fresh r =>
    rw [patch]
    rcases templ_safe (ground q x.head) r x.head with h|⟨a,h,_⟩
    · exact Tree.clear_down h _
    rw [h]; trivial
  | pending _ _ _ h => exact Tree.clear_down h _

theorem root_source {q a : ℚ} {x : Term} {s : Slot}
    (h : markRoot (draw q x s).head = some a) : markRoot x.head = some a := by
  rw [draw,Tree.head_fill (patch_solid q x s)] at h
  cases s with
  | fresh r =>
    rw [patch] at h
    rcases templ_safe (ground q x.head) r x.head with c|⟨v,c,k⟩
    · rw [Tree.clear_root c] at h
      contradiction
    rw [k]
    rw [c] at h
    exact h
  | pending _ _ _ c =>
    rw [patch,Tree.clear_root c] at h
    contradiction

open scoped Classical in
noncomputable def resolve (t : Term) (u : stampable t) (v : Tree.clear t) : Option Port × Slot :=
  if h : t.head = .hole then
    match t with
    | .hole p r => (p,.fresh r)
    | _ => (none,.fresh .finish)
  else (none,.pending t u h v)

theorem resolve_ok (q : ℚ) (x t : Term) (u : stampable t) (v : Tree.clear t) :
    draw q (move x (resolve t u v).1) (resolve t u v).2 = t.fill (attach q x) := by
  unfold resolve
  split
  · next h =>
    cases t <;> try contradiction
    exact draw_fresh ..
  · rfl

theorem after_safe {t : Term} (h : stampable t) (p : Port) :
    stampable (Tree.down 0 t p) := by
  intro i
  rw [Tree.down_map]
  exact pool_down _ _ (h i)

noncomputable def slide (q : ℚ) (x : Term) (s : Slot) : Option Port → Option Port × Slot
  | none => (none,s)
  | some p => resolve (Tree.down 0 (patch q x s) p)
      (after_safe (patch_safe q x s) p) (patch_clear q x s p)

theorem slide_ok (q : ℚ) (x : Term) (s : Slot) (p : Option Port) :
    draw q (move x (slide q x s p).1) (slide q x s p).2 = move (draw q x s) p := by
  cases p with
  | none => rfl
  | some p =>
    rw [slide,resolve_ok,move,draw,Tree.down_fill (patch_solid q x s)]

def unpack (e : Env Stamp) (k : Kind Stamp) : Digit → Tree Stamp
  | .inl r => templ e r k
  | .inr t => t.val

theorem unpack_eq (q : ℚ) (x : Term) (s : Slot) (i : Nat) :
    unpack ((ground q x.head).map (stamp i)) (x.head.map (stamp i)) (slotDigit i s) =
    (patch q x s).map (stamp i) := by
  cases s with
  | fresh r => exact (templ_map ..).symm
  | pending => rfl

end Bloom.Search.RealSpace.Radical.Uniform

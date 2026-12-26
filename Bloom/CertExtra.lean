import Bloom.CertTag

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep.Collapsed.Rule
open V

variable (sqrt : Root K) {vals : Param → K}

def vectorQ (sqrt : Root K) (vals : Param → K) (r : Rule) :=
  let q := actual (K:=K) r.q
  match r.second with
  | none => q
  | some i => cross q (Expr.point sqrt vals (node r.base) - Expr.point sqrt vals (node i))

def height (sqrt : Root K) (vals : Param → K) (r : Rule) (p : V K) :=
  dot (r.vectorQ sqrt vals) p

def level (sqrt : Root K) (vals : Param → K) (r : Rule) :=
  r.height sqrt vals (Expr.point sqrt vals (node r.base))

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem value (vals : Param → K) (r : Rule) (p : Pt) :
    Expr.eval sqrt vals (r.test p) =
      r.height sqrt vals (Expr.point sqrt vals p) - r.level sqrt vals := by
  let pt := Expr.point sqrt vals
  unfold test level height vectorQ
  cases h : r.second with
  | none => exact Leaf.linear (actual r.q) (pt p) (pt (node r.base))
  | some i =>
    exact Leaf.scalar_triple (actual r.q) (pt (node r.base)-pt (node i)) (pt p) (pt (node r.base))

theorem accepted (params : Brackets bounds vals) {r : Rule}
    (e : r.extra = false ∨ r.base = 2 ∧ r.second = some 20) {i : Nat} (h : r.accept i) :
    r.height sqrt vals (Expr.point sqrt vals (node i)) = r.level sqrt vals := by
  let p := Expr.point sqrt vals
  have aux (j : Nat) (h : r.second = some j)
      (hz : cross (p (node r.base)-p (node j)) (p (node i)-p (node r.base)) = ⟨0,0,0⟩) :
      r.height sqrt vals (p (node i)) = r.level sqrt vals := by
    have he := Leaf.scalar_triple (actual r.q) (p (node r.base)-p (node j))
      (p (node i)) (p (node r.base))
    rw [hz] at he
    have zero (q : V K) : dot q ⟨0,0,0⟩ = 0 := by simp only [dot]; grind
    rw [zero] at he
    unfold level height vectorQ
    rw [h]
    have aux : ∀ x y : K, 0 = x-y → x = y := by intros; grind
    exact aux _ _ he
  simp only [accept,allowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with (rfl|h)|⟨h,rfl⟩
  · rfl
  · apply aux i h
    simp only [cross,sub_eq,V.mk.injEq]
    grind
  · obtain ⟨b,s⟩ := e.resolve_left (by simp [h])
    apply aux 20 s
    rw [b]
    have eq : p (node 17) = p (node 2) := (collapse sqrt params).2
    rw [← eq]
    exact Leaf.along sqrt params .C (by decide +kernel) (by decide +kernel)

def seam (sqrt : Root K) (vals : Param → K) (r : Rule) :=
  Hull fun p => ∃ i, r.allowed i ∧ Expr.point sqrt vals (node i) = p

def sweep (sqrt : Root K) (vals : Param → K) (r : Rule) :=
  Hull fun p => ∃ u ∈ r.moving, Expr.point sqrt vals u.point = p

theorem expansion (params : Brackets bounds vals) {r : Rule}
    (lt : Expr.eval sqrt vals (r.leaf.start.getD 0) < Expr.eval sqrt vals r.leaf.finish)
    {z : K} (lo : Expr.eval sqrt vals (r.leaf.start.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals r.leaf.finish)
    {q : V K} (h : r.leaf.body sqrt vals z q) : r.sweep sqrt vals q := by
  apply Hull.nest h
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨p,hp,he⟩ := convert _ _ _ hu
  have hp' : p ∈ r.source := hp
  have eq : position sqrt vals r.leaf.key.hinge u z =
      position sqrt vals r.key.hinge p z := by unfold position; rw [he]; rfl
  have h1 : r.left p ∈ r.moving := by
    simp only [moving,List.mem_append]
    exact .inl (.inl (List.mem_map.mpr ⟨p,hp',rfl⟩))
  have h2 : r.tangent p ∈ r.moving := by
    simp only [moving,List.mem_append]
    exact .inl (.inr (List.mem_map.mpr ⟨p,hp',rfl⟩))
  have h3 : r.right p ∈ r.moving := by
    simp only [moving,List.mem_append]
    exact .inr (List.mem_map.mpr ⟨p,hp',rfl⟩)
  obtain ⟨a,b,c,ha,hb,hc,_,tot,eq'⟩ :=
    Arc.triangle (origin sqrt vals r.key.hinge) (vector sqrt vals r.key.hinge)
      (Expr.point sqrt vals p.point) (r.leaf.start_nonnegative sqrt params) lt lo hi
  rw [eq]
  unfold position
  rw [eq']
  refine Hull.mix ha hb hc tot (.point ⟨_,h1,?_⟩) (.point ⟨_,h2,?_⟩) (.point ⟨_,h3,?_⟩)
  · exact turn_eq sqrt vals _ p r.leaf.start
  · exact Leaf.mid_eq sqrt vals r.leaf p
  · exact turn_eq sqrt vals _ p (some r.leaf.finish)

theorem contact (params : Brackets bounds vals) {r : Rule} (mem : r ∈ rules)
    {z : K} (lo : Expr.eval sqrt vals (r.leaf.start.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals r.leaf.finish)
    {q : V K} (hp : r.leaf.body sqrt vals z q) (hq : r.leaf.obstacle sqrt vals q) :
    r.seam sqrt vals q := by
  have ok := List.all_eq_true.mp verified r mem
  have lt : Expr.eval sqrt vals (r.leaf.start.getD 0) < Expr.eval sqrt vals r.leaf.finish :=
    OrderedAdd.sub_pos_iff.mp (Expr.pos sqrt params ((Bool.and_eq_true _ _).mp ok).2)
  have h := expansion sqrt params lt lo hi hp
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  let n := r.vectorQ sqrt vals
  let b := r.level sqrt vals
  have low : b ≤ dot n q := by
    refine (Hull.section_lower (n:=n) (r:=b) (Q:=fun _ => True) h ?_).1
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_, fun _ => .point trivial⟩
    rcases ok.1.1.2 u hu with h | h
    · cases e : u.tag with
      | none => simp [e] at h
      | some i =>
        have ha : r.accept i := by simpa [e] using h
        rw [tag sqrt params hu i e]
        exact le_of_eq (accepted sqrt params ok.1.1.1 ha).symm
    · have p := Expr.pos sqrt params h
      rw [value] at p
      exact le_of_lt (OrderedAdd.sub_pos_iff.mp p)
  suffices dot n q ≤ b ∧ (dot n q = b → r.seam sqrt vals q) from
    this.2 (le_antisymm this.1 low)
  apply Hull.section_upper hq
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨p,hp,e⟩ := convert _ _ _ hu
  have hp' : p ∈ r.fixed := hp
  rw [← e]
  rcases ok.1.2 p hp' with h | h
  · cases he : p.tag with
    | none => simp [he] at h
    | some i =>
      have ha : r.allowed i := by simpa [he] using h
      have acc : r.accept i := by simp [accept,ha]
      rw [local_tag sqrt params hp i he]
      exact ⟨le_of_eq (accepted sqrt params ok.1.1.1 acc),fun _ => .point ⟨i,ha,rfl⟩⟩
  · have pos : 0 < -Expr.eval sqrt vals (r.test p.point) := Expr.pos sqrt params h
    rw [value] at pos
    change r.height sqrt vals (Expr.point sqrt vals p.point) ≤ r.level sqrt vals ∧
      (r.height sqrt vals (Expr.point sqrt vals p.point) = r.level sqrt vals → _)
    grind

end Ref.Sweep.Collapsed.Rule
end Bloom.Cert

import Bloom.CertExtra

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep.Collapsed.Rule
open V

def release (r : Rule) := r.source.all fun p =>
  (r.right p).tag == some r.base || Expr.positive bounds (r.test (r.right p).point)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem success : rules.all (fun r => r.key.fixed == .H || r.release) = true := by decide +kernel

variable (sqrt : Root K) {vals : Param → K}

theorem bound (params : Brackets bounds vals) {r : Rule} (mem : r ∈ rules)
    {u : Corner} (hu : u ∈ r.moving) :
    r.level sqrt vals ≤ r.height sqrt vals (Expr.point sqrt vals u.point) := by
  have ok := List.all_eq_true.mp verified r mem
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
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

theorem released (params : Brackets bounds vals) {r : Rule} (mem : r ∈ rules)
    (free : r.key.fixed ≠ .H)
    {z : K} (lo : Expr.eval sqrt vals (r.leaf.start.getD 0) < z)
    (hi : z ≤ Expr.eval sqrt vals r.leaf.finish)
    {q : V K} (hp : r.leaf.body sqrt vals z q) (hq : r.leaf.obstacle sqrt vals q) :
    q = Expr.point sqrt vals (node r.base) := by
  have seam := contact sqrt params mem (le_of_lt lo) hi hp hq
  have ok := List.all_eq_true.mp verified r mem
  have lt : Expr.eval sqrt vals (r.leaf.start.getD 0) < Expr.eval sqrt vals r.leaf.finish :=
    OrderedAdd.sub_pos_iff.mp (Expr.pos sqrt params ((Bool.and_eq_true _ _).mp ok).2)
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  let n := r.vectorQ sqrt vals
  let v := r.level sqrt vals
  have hlevels : dot n q ≤ v := by
    apply Hull.ceiling seam
    rintro _ ⟨i,hi,rfl⟩
    have acc : r.accept i := by simp [accept,hi]
    exact le_of_eq (accepted sqrt params ok.1.1.1 acc)
  suffices v ≤ dot n q ∧ (v = dot n q → True ∧ q = Expr.point sqrt vals (node r.base)) from
    (this.2 (le_antisymm this.1 hlevels)).2
  apply Hull.extreme hp
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨p,hp,e⟩ := convert _ _ _ hu
  have hp' : p ∈ r.source := hp
  have h1 : r.left p ∈ r.moving :=
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,hp',rfl⟩))))
  have h2 : r.tangent p ∈ r.moving :=
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,hp',rfl⟩))))
  have h3 : r.right p ∈ r.moving := List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,hp',rfl⟩))
  obtain ⟨a,b,c,ha,hb,hc,pc,tot,eq⟩ :=
    Arc.triangle (origin sqrt vals r.key.hinge) (vector sqrt vals r.key.hinge)
      (Expr.point sqrt vals p.point) (r.leaf.start_nonnegative sqrt params) lt (le_of_lt lo) hi
  have proj : dot n (position sqrt vals r.leaf.key.hinge u z) =
      a*r.height sqrt vals (Expr.point sqrt vals (r.left p).point) +
      b*r.height sqrt vals (Expr.point sqrt vals (r.tangent p).point) +
      c*r.height sqrt vals (Expr.point sqrt vals (r.right p).point) := by
    unfold position
    rw [← e]
    change dot n (Arc.turn (origin sqrt vals r.key.hinge) (vector sqrt vals r.key.hinge) _ _) = _
    have A := turn_eq sqrt vals r.key.hinge p r.leaf.start
    have B := Leaf.mid_eq sqrt vals r.leaf p
    have C := turn_eq sqrt vals r.key.hinge p (some r.leaf.finish)
    rw [eq,Arc.linear,Arc.linear,Arc.project_scale,Arc.project_scale,Arc.project_scale]
    unfold height left tangent right shift
    dsimp only
    rw [A,B,C]
    rfl
  rw [proj]
  have sup := Weight.support ha hb hc tot (bound sqrt params mem h1)
    (bound sqrt params mem h2) (bound sqrt params mem h3)
  refine ⟨sup.1,?_⟩
  intro tie
  have pc' := pc lo
  have same := (sup.2 tie).2.2.resolve_left (by grind)
  have rel := List.all_eq_true.mp success r mem
  simp only [Bool.or_eq_true,beq_iff_eq,free,false_or,release,List.all_eq_true] at rel
  rcases rel p hp' with h | h
  · obtain ⟨tag,keep⟩ := Option.filter_eq_some_iff.mp
      (show p.tag.filter (keeps r.key.hinge) = some r.base from h)
    refine ⟨trivial,?_⟩
    unfold position
    rw [← e,local_tag sqrt params hp _ tag]
    exact stationary _ _ _ (alias_parallel sqrt params keep) z
  · have pos := Expr.pos sqrt params h
    rw [value,← same] at pos
    grind

end Ref.Sweep.Collapsed.Rule
end Bloom.Cert

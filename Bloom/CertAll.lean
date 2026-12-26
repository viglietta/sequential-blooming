import Bloom.CertInventory

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep
open Collapsed V

def Key.facePair (k : Key) : Leaf := ⟨k,.whole,⟨0,0,0⟩⟩

def Key.contactSet (sqrt : Root K) (vals : Param → K) (k : Key) (after : Bool) :=
  Hull fun p => ∃ i ∈ (if after then k.remaining else k.labels), Expr.point sqrt vals (node i) = p

variable (sqrt : Root K) {vals : Param → K}

theorem alias_eq (params : Brackets bounds vals) (i : Nat) :
    Expr.point sqrt vals (node (label i)) = Expr.point sqrt vals (node i) := by
  unfold label
  split
  · subst i
    exact (collapse sqrt params).1.symm
  · split
    · subst i
      exact (collapse sqrt params).2.symm
    · rfl

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem transfer {r : Rule} {p : V K} {after : Bool}
    (h : r.seam sqrt vals p) (ok : validated r)
    (later : after = true → r.key.fixed = .H ∨ direct r.key = true) :
    r.key.contactSet sqrt vals after p := by
  simp only [validated,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  apply Hull.nest h
  rintro _ ⟨i,hi,rfl⟩
  have e : i ∈ r.base :: r.second.toList := by
    simp only [Rule.allowed,decide_eq_true_eq] at hi
    rcases hi with rfl|he
    · simp
    · simp [he]
  refine Hull.point ⟨i,?_,rfl⟩
  split
  · next t =>
      exact (ok.2.resolve_left (by have := later t; grind)) i e
  · exact ok.1.1 i e

private theorem original (params : Brackets bounds vals) {l : Leaf} (mem : l ∈ leaves)
    {z : K} (lo : Expr.eval sqrt vals (l.start.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals l.finish)
    {p : V K} (hp : l.body sqrt vals z p) (hq : l.obstacle sqrt vals p)
    {after : Bool} (later : after = true → Expr.eval sqrt vals (l.key.lo.getD 0) < z) :
    l.key.contactSet sqrt vals after p := by
  have h := Leaf.shared sqrt params mem lo hi hp hq
  have ok := List.all_eq_true.mp classification.1 l mem
  simp only [classified,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  cases e : after with
  | false =>
    apply Hull.nest h
    rintro _ ⟨i,hi,rfl⟩
    exact Hull.point ⟨label i,ok.1.1 i hi,alias_eq sqrt params i⟩
  | true =>
    rcases ok.2 with n | n
    · have lt : Expr.eval sqrt vals (l.start.getD 0) < z := by
        rw [Leaf.start,ite_eq_right n]
        exact later e
      obtain ⟨i,he,eq⟩ := Leaf.single sqrt params mem lt hi hp hq
      exact Hull.point ⟨label i,ok.1.2 i (by simp [he]),(alias_eq sqrt params i).trans eq.symm⟩
    · apply Hull.nest h
      rintro _ ⟨i,hi,_⟩
      simp [n] at hi

theorem all_contacts (params : Brackets bounds vals) {k : Key} (mem : k ∈ proved)
    {z : K} (lo : Expr.eval sqrt vals (k.lo.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals k.hi) {p : V K}
    (hp : k.facePair.body sqrt vals z p) (hq : k.facePair.obstacle sqrt vals p)
    {after : Bool} (later : after = true → Expr.eval sqrt vals (k.lo.getD 0) < z) :
    k.contactSet sqrt vals after p := by
  obtain ⟨all,skip⟩ := List.mem_filter.mp mem
  by_cases directPair : direct k = true
  · have hh : k ∈ allPairs.filter direct := List.mem_filter.mpr ⟨all,directPair⟩
    rw [neighbors_ok.1] at hh
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
    exact transfer sqrt (Rule.neighbor_contact sqrt params hr lo hi hp hq)
      (List.all_eq_true.mp classification.2.2 r hr) (fun _ => .inr directPair)
  by_cases extra : k ∈ omitted
  · have hh : k ∈ omitted.filter (fun k => k ∉ Collapsed.pending) := List.mem_filter.mpr ⟨extra,skip⟩
    rw [Collapsed.coverage.1] at hh
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
    have good := List.all_eq_true.mp classification.2.1 r hr
    have ht := Rule.contact sqrt params hr lo hi hp hq
    by_cases left : after = true ∧ r.key.fixed ≠ .H
    · have eq := Rule.released sqrt params hr left.2 (later left.1) hi hp hq
      simp only [validated,Bool.and_eq_true,decide_eq_true_eq] at good
      exact Hull.point ⟨r.base,by simp [left.1,good.1.2],eq.symm⟩
    · exact transfer sqrt ht good (by grind)
  · have hk : k ∈ expected := List.mem_filter.mpr ⟨all,by simp [directPair,extra]⟩
    obtain ⟨l,hl,rfl,low,high,_⟩ := covered sqrt params hk lo hi
    exact original sqrt params hl low high hp hq later

end Ref.Sweep
end Bloom.Cert

import Bloom.CertCoverage
import Bloom.CertSeparator
import Bloom.CertStages

namespace Bloom.Cert

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Ref.Sweep

variable {vals : Param → K}

theorem signs (sqrt : Root K) (params : Brackets bounds vals)
    {l : Leaf} (mem : l ∈ leaves) : l.Separated sqrt vals := by
  obtain ⟨c,hc,e⟩ := List.mem_flatMap.mp mem
  exact Leaf.sound sqrt params (List.all_eq_true.mp (List.all_eq_true.mp passed c hc) l e)

theorem covered (sqrt : Root K) (params : Brackets bounds vals)
    {k : Key} (eligible : k ∈ expected)
    {z : K} (lo : Expr.eval sqrt vals (k.lo.getD 0) ≤ z)
    (hi : z ≤ Expr.eval sqrt vals k.hi) :
    ∃ l ∈ leaves, l.key = k ∧
      Expr.eval sqrt vals (l.start.getD 0) ≤ z ∧ z ≤ Expr.eval sqrt vals l.finish ∧
      l.Separated sqrt vals := by
  rw [← coverage.2.2.2.2.2] at eligible
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp eligible
  have incl (l : Leaf) (hl : l ∈ c.leaves) : l ∈ leaves :=
    List.mem_flatMap.mpr ⟨c,hc,hl⟩
  cases h : c.q' with
  | none =>
    have mem := incl ⟨c.key,.whole,c.q⟩ (by simp [Hint.leaves,h])
    exact ⟨_,mem,rfl,lo,hi,signs sqrt params mem⟩
  | some q =>
    rcases le_total (a := z) (b := Expr.eval sqrt vals c.key.mid) with r | r
    · have mem := incl ⟨c.key,.first,c.q⟩ (by simp [Hint.leaves,h])
      exact ⟨_,mem,rfl,lo,r,signs sqrt params mem⟩
    · have mem := incl ⟨c.key,.last,q⟩ (by simp [Hint.leaves,h])
      exact ⟨_,mem,rfl,r,hi,signs sqrt params mem⟩

end Ref.Sweep
end Bloom.Cert

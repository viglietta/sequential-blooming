import Bloom.CertCoverage
import Bloom.CertArcLink

namespace Bloom.Cert.Ref.Sweep.Leaf

def apex (l : Leaf) := if l.extra = some 17 then [17] else l.residual

def checkApex (l : Leaf) : Bool :=
  decide (l.apex.length ≤ 1) &&
  (l.right.all fun v =>
    !(l.exempt v.tag) || decide (l.apex ≠ [] ∧ v.tag = some (l.apex.headD 0))) &&
  (decide (l.extra ≠ some 17) || decide (l.key = ⟨6,.C,.G⟩ ∧ l.residual = []))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem approved : leaves.all checkApex = true := by decide +kernel

theorem apex_tag {l : Leaf} (mem : l ∈ leaves) {p : Corner} (hp : p ∈ l.source)
    (h : l.exempt (l.high p).tag = true) :
    l.apex ≠ [] ∧ (l.high p).tag = some (l.apex.headD 0) := by
  have hh := List.all_eq_true.mp approved l mem
  simp only [checkApex,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at hh
  have hi : l.high p ∈ l.right := List.mem_map.mpr ⟨p,hp,rfl⟩
  exact (hh.1.2 _ hi).resolve_left (by simp [h])

end Bloom.Cert.Ref.Sweep.Leaf

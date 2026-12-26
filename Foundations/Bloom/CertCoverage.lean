import Bloom.CertHints

namespace Bloom.Cert.Ref.Sweep

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

theorem coverage :
    allPairs.length = 291 ∧ (allPairs.filter direct).length = 14 ∧
    (allPairs.filter fun k => k ∈ omitted) = omitted ∧
    expected.length = 261 ∧ expected.Nodup ∧ hints.map Hint.key = expected := by decide +kernel

def leaves := hints.flatMap Hint.leaves
def contacts (n : Nat) := (leaves.filter fun l => l.common.length = n).length
def extended := leaves.filterMap fun l => l.extra.map fun j => (l.key,j)
def pending := leaves.flatMap fun l => l.releases.map fun p => (l.key,p)
def splitKeys := (hints.filter fun c => c.q'.isSome).map Hint.key

theorem histogram :
    leaves.length = 263 ∧ contacts 0 = 234 ∧ contacts 1 = 10 ∧ contacts 2 = 19 ∧
    splitKeys = [⟨8,.c,.d⟩,⟨11,.a,.H⟩] ∧
    extended = [(⟨4,.E,.a⟩,3),(⟨5,.B,.A⟩,1),(⟨6,.C,.G⟩,17)] ∧
    pending = [(⟨0,.Z,.c⟩,14,1),(⟨2,.b,.A⟩,8,5),(⟨2,.b,.D⟩,10,5),
      (⟨4,.E,.A⟩,18,5),(⟨4,.E,.a⟩,1,5),(⟨5,.B,.a⟩,0,11)] := by decide +kernel

theorem expected_iff (k : Key) :
    k ∈ expected ↔ k.stage < schedule.length ∧ k.moving ∈ faces ∧ k.fixed ∈ faces ∧
      k.hinge ∈ path k.moving ∧ k.hinge ∉ path k.fixed ∧
      (k.moving ≠ k.hinge ∨ k.fixed ≠ parent k.hinge) ∧ k ∉ omitted := by
  simp only [expected,List.mem_filter,allPairs,List.mem_flatMap,List.mem_filterMap,
    List.mem_range,Bool.and_eq_true,decide_eq_true_eq,direct]
  constructor
  · rintro ⟨⟨n,hn,m,hm,f,hf,e⟩,hd,ho⟩
    split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
    · subst k
      grind
  · rintro ⟨hn,hm,hf,ha,hb,hd,ho⟩
    refine ⟨⟨k.stage,hn,k.moving,hm,k.fixed,hf,?_⟩,?_,ho⟩
    · simp [ha,hb]
    · grind

end Bloom.Cert.Ref.Sweep

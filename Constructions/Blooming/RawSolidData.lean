import Blooming.CornerInput

namespace Bloom.Plan
open Target Pattern

structure Raw (n : Nat) where
  normal : Face n → PointQ
  offset : Face n → ℚ
  locate : Triple n → PointQ

namespace Raw
variable {n : Nat} (r : Raw n)

def qdot (p q : PointQ) : ℚ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

structure Signs (r : Raw n) : Prop where
  positive : 0 < n
  tight : ∀ x ∈ vertices n, ∀ f ∈ corners x, qdot (r.normal f) (r.locate x) = r.offset f
  slack : ∀ x ∈ vertices n, ∀ f ∉ corners x, qdot (r.normal f) (r.locate x) < r.offset f

def check : Bool :=
  decide (0 < n) && (vertices n).all fun x => (faces n).all fun f =>
    if f ∈ corners x then decide (qdot (r.normal f) (r.locate x) = r.offset f)
    else decide (qdot (r.normal f) (r.locate x) < r.offset f)

theorem check_iff : r.check = true ↔ r.Signs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨pos,h⟩
    refine ⟨pos,?_,?_⟩
    · intro x hx f hf
      simpa only [ite_eq_left hf,decide_eq_true_eq] using h x hx f ((face_count n).2.2 f)
    · intro x hx f hf
      simpa only [ite_eq_right hf,decide_eq_true_eq] using h x hx f ((face_count n).2.2 f)
  intro h
  refine ⟨h.positive,?_⟩
  intro x hx f _
  split
  · exact decide_eq_true (h.tight _ hx _ ‹_›)
  · exact decide_eq_true (h.slack _ hx _ ‹_›)

end Raw
end Bloom.Plan

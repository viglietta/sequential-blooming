import Bloom.PatternOrientation

namespace Bloom.Pattern
variable {n : Nat}

private theorem snoc {x y z : Triple n} (p : Walk CutEdge x y) (q : CutEdge y z) :
    Walk CutEdge x z := by
  induction p with
  | stay => exact .step q (.stay _)
  | step e _ ih => exact .step e (ih q)

theorem connected {x y : Triple n} (hx : x ∈ vertices n) (hy : y ∈ vertices n) :
    Walk CutEdge x y := by
  have p := real_walk hx
  have q := real_walk hy
  generalize core n 4 = z at p q
  clear hx hy
  induction q with
  | stay => exact p
  | @step a b c e _ ih =>
    exact snoc (ih p) (cut_symm e)

theorem backtrack (pos : 0 < n) {J : Type} (start : J) (v : J → Triple n)
    (left right : J → J)
    (before : ∀ i, CutEdge (v i) (v (left i)))
    (after : ∀ i, CutEdge (v i) (v (right i))) :
    ∃ i, v (left i) = v (right i) := by
  obtain ⟨_,_,⟨i,rfl⟩,h⟩ := acyclic n pos (fun x => ∃ j, x = v j)
    ⟨_,(before start).1.1, start,rfl⟩
  exact ⟨i,h _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ (before i) (after i)⟩

end Bloom.Pattern

import Blooming.GridFactor
import Blooming.BloomingFamily
import Blooming.DilateSupplied

namespace Bloom.Dilate

noncomputable def integral {n : Nat} (d : Angular.Supplied n) : Angular.Supplied n :=
  supplied (factor d.drawing.vertices) (factor_pos _) d

theorem integral_vertices {n : Nat} (d : Angular.Supplied n) :
    integerVertices (integral d).drawing :=
  factor_grid d.drawing.vertices

theorem integral_legal {n : Nat} (d : Angular.Supplied n) (m : Search.Mode) :
    Search.legal (integral d).drawing.solid m = Search.legal d.drawing.solid m :=
  legal (factor d.drawing.vertices) (factor_pos _) d.drawing m

theorem integral_optimal {n : Nat} (d : Angular.Supplied n) :
    (integral d).optimal ↔ d.optimal :=
  optimal (factor d.drawing.vertices) (factor_pos _) d

theorem integral_shape {n : Nat} (d : Angular.Supplied (n+16))
    (h : Nonempty (Plan.Shape (n:=n) d.drawing.solid)) :
    Nonempty (Plan.Shape (n:=n) (integral d).drawing.solid) :=
  h.elim fun s => ⟨shape (factor d.drawing.vertices) (factor_pos _) s⟩

theorem integral_count {n : Nat} (d : Angular.Supplied n) :
    (integral d).drawing.vertices.length = d.drawing.vertices.length :=
  List.length_map (point (factor d.drawing.vertices))

end Bloom.Dilate

namespace Bloom.Compact.Example
open Logic (Word)
open Spatial Dilate
variable {n : Nat}

theorem integer_family (x y : Word n) :
    ∃ d : Angular.Supplied (hingeCount x y),
      integerVertices d.drawing ∧
      d.optimal ∧ Nonempty (Plan.Shape (n:=Logic.N (register x y)) d.drawing.solid) ∧
      hingeCount x y + 1 = 38*n+33 ∧
      d.drawing.vertices.length = 76*n+62 ∧
      d.sequence.length = 38*n+33 ∧ d.index.val = 6*n+4 ∧
      d.stop = pause x y ∧ d.sequence = emitted x y ∧ d.index = index x y ∧
      (∀ mode, Target.Wins d.drawing mode ↔ x = y) ∧
      ∀ mode k, Meter (parallel n) (orient x) (orient y) d.drawing.solid mode k ↔
        x = y ∧ 3 ≤ k ∧ k%2 = 1 := by
  obtain ⟨d,o,s,f,c,l,i,q,e,j,u,t⟩ := physical_family x y
  refine ⟨integral d,integral_vertices d,(integral_optimal d).mpr o,
    integral_shape (n:=Logic.N (register x y)) d s,f,(integral_count d).trans c,
    l,i,q,e,j,?_,?_⟩
  · intro mode
    rw [Target.Wins,integral_legal]
    exact u mode
  · intro mode k
    rw [Meter,integral_legal]
    exact t mode k

theorem integer_71_no_pause_impossible :
    ∃ d : Angular.Supplied (hingeCount left right),
      integerVertices d.drawing ∧
      d.optimal ∧ Nonempty (Plan.Shape (n:=Logic.N (register left right)) d.drawing.solid) ∧
      hingeCount left right + 1 = 71 ∧ d.drawing.vertices.length = 138 ∧
      d.sequence.length = 71 ∧ d.index.val = 10 ∧ d.stop = pause left right ∧
      (∀ i, d.sequence.count i = if i = d.index then 2 else 1) ∧
      d.drawing.solid.Paused d.index d.whenPaused
        (time.rest (folded _)) (time.rest (flat _)) 71 ∧
      ∀ mode, ¬ Target.Wins d.drawing mode := by
  obtain ⟨d,g,o,s,f,c,l,i,q,e,j,u,_⟩ := integer_family left right
  have n : d.sequence.length = 71 := l
  have w := d.valid.paused
  rw [n] at w
  refine ⟨d,g,o,s,f,c,n,i,q,?_,w,fun mode win => apart ((u mode).mp win)⟩
  intro k
  rw [e,j]
  exact multiplicity left right k

end Bloom.Compact.Example

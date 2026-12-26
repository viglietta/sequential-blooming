import Blooming.Theorem
import Blooming.Example

namespace Bloom
open Plan.EmitPlane.Instrument
open Compact

theorem blooming_shortest (v : Compact.Emit.Fixed) :
    ∃ d : Angular.Supplied (Compact.hinges v.G v.a v.b),
      d.optimal ∧ d.index = Compact.selector v.G v.a v.b ∧
      Nonempty (Plan.Shape (n:=Logic.N (Compact.Emit.register v)) d.drawing.solid) ∧
      ∀ mode, ∀ l, Compact.Linear.Sparse v.G 2 → Compact.Least v.G v.a v.b l →
        (∃ u, Compact.Linear.Turns v.G v.a v.b d.drawing.solid mode u ∧
          (∀ k, Compact.Linear.Turns v.G v.a v.b d.drawing.solid mode k → u ≤ k) ∧
          Compact.hinges v.G v.a v.b + l + 2 - l%2 ≤ u ∧
          u < 2*Compact.hinges v.G v.a v.b + 22*l) ∧
        Compact.Meter v.G v.a v.b d.drawing.solid mode (l+3-l%2) ∧
        ∀ k, Compact.Meter v.G v.a v.b d.drawing.solid mode k → l+3-l%2 ≤ k := by
  obtain ⟨b,p,h,t⟩ := Forge.verified.apply
  obtain ⟨a⟩ := t b p le_rfl v
  refine ⟨a.supplied,a.optimal,rfl,⟨(Forge.generated p h v).valid.table.shape⟩,?_⟩
  intro mode l sp dist
  exact ⟨Compact.Linear.shortest v.G v.a v.b v.ha v.hb a.block a.forward mode sp dist,
    Compact.minimum v.G v.a v.b v.ha v.hb a.block a.forward mode dist⟩

namespace Compact.Example
open Logic (Word)
open Spatial
variable {n : Nat}

theorem physical_family (x y : Word n) :
    ∃ d : Angular.Supplied (hingeCount x y),
      d.optimal ∧ Nonempty (Plan.Shape (n:=Logic.N (register x y)) d.drawing.solid) ∧
      hingeCount x y + 1 = 38*n+33 ∧
      d.drawing.vertices.length = 76*n+62 ∧
      d.sequence.length = 38*n+33 ∧ d.index.val = 6*n+4 ∧
      d.stop = pause x y ∧ d.sequence = emitted x y ∧ d.index = index x y ∧
      (∀ mode, Target.Wins d.drawing mode ↔ x = y) ∧
      ∀ mode k, Meter (parallel n) (orient x) (orient y) d.drawing.solid mode k ↔
        x = y ∧ 3 ≤ k ∧ k%2 = 1 := by
  let v : Compact.Emit.Fixed := ⟨3*n,parallel n,orient x,orient y,good x,good y⟩
  obtain ⟨b,p,h,t⟩ := Forge.verified.apply
  obtain ⟨a⟩ := t b p le_rfl v
  have count : a.supplied.drawing.vertices.length = 2*Logic.N (register x y)+30 :=
    (Forge.generated p h v).valid.table.shape.cardinality.1
  rw [data_size x y] at count
  refine ⟨a.supplied,a.optimal,⟨(Forge.generated p h v).valid.table.shape⟩,?_,
    count.trans (by omega),instruction_count x y,index_value x y,rfl,rfl,rfl,?_,?_⟩
  · rw [hinge_size x y]
  · intro mode
    exact (a.answer mode).symm.trans
      ((reach_iff _ _ _ (good x) (good y)).trans (puzzle x y))
  intro mode k
  exact (physical _ _ _ (good x) (good y) a.block a.forward mode k).trans
    ((spectrum _ _ _ (good x) (good y) k).symm.trans (feasible x y k))

theorem physical_71_no_pause_impossible :
    ∃ d : Angular.Supplied (hingeCount left right),
      d.optimal ∧ Nonempty (Plan.Shape (n:=Logic.N (register left right)) d.drawing.solid) ∧
      hingeCount left right + 1 = 71 ∧ d.drawing.vertices.length = 138 ∧
      d.sequence.length = 71 ∧ d.index.val = 10 ∧ d.stop = pause left right ∧
      (∀ i, d.sequence.count i = if i = d.index then 2 else 1) ∧
      d.drawing.solid.Paused d.index d.whenPaused
        (time.rest (folded _)) (time.rest (flat _)) 71 ∧
      ∀ mode, ¬ Target.Wins d.drawing mode := by
  obtain ⟨d,o,s,f,c,l,i,q,e,j,u,_⟩ := physical_family left right
  have n : d.sequence.length = 71 := l
  have w := d.valid.paused
  rw [n] at w
  refine ⟨d,o,s,f,c,n,i,q,?_,w,fun mode win => apart ((u mode).mp win)⟩
  intro k
  rw [e,j]
  exact multiplicity left right k

end Compact.Example
end Bloom

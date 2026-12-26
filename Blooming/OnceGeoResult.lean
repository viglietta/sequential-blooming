import Blooming.OnceGeoPhysical

namespace Bloom.OnceGeo
open Compact.Emit

theorem reduce :
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ v : Fixed, ∀ h : Active v,
        ∃ d : Angular.Supplied (Logic.N (swap v) + 16), d.drawing.word = f (encode v) ∧
          Nonempty (Plan.Shape (n:=Logic.N (swap v)) d.drawing.solid) ∧
          ∀ m, Motion.Success (Once.only (Search.legal d.drawing.solid m)) ↔
            Once.Both v.G ⟨0,by have := wide h;omega⟩ ⟨1,by have := wide h;omega⟩ := by
  obtain ⟨f,t,p⟩ := physical
  refine ⟨f,t,fun v h => ?_⟩
  let i : Fin v.m := ⟨0,by have := wide h; omega⟩
  let j : Fin v.m := ⟨1,by have := wide h; omega⟩
  have eq : swap v = Once.aimed v.G v.a v.b i j := by
    rw [swap,ix,iy,dite_eq_left h,dite_eq_left h];rfl
  have r := p v
  rw [eq] at r
  obtain ⟨d,e,s,fw,rates,q,b⟩ := r
  have u := Once.bounds (graph v).bounds (Compact.pos i) (Compact.pos j)
  have both := Once.equivalence v.G v.a v.b i j v.ha v.hb (d:=d.drawing.solid.motion)
    fw (Reading.barriers u b) rfl d.drawing.solid.safe
  refine ⟨d,e,s,?_⟩
  intro m
  cases m with
  | strict => exact both.1
  | weak => exact both.2

end Bloom.OnceGeo

import Blooming.Theorem
import Blooming.OnceGeoBase
import Blooming.OnceLogicCompact

namespace Bloom.OnceGeo
open Compact.Emit Plan.EmitPlane Plan.EmitPlane.Instrument.Forge
noncomputable section

def Physical (v : Fixed) (t : Logic.Test (v.m+2) (Compact.Aux v.m v.G.length)) (w : Complexity.Word) :=
  ∃ d : Angular.Supplied (Logic.N t+16), d.drawing.word = w ∧
    Nonempty (Plan.Shape (n:=Logic.N t) d.drawing.solid) ∧
    Route.Forward t d.drawing.solid.motion.Strict ∧
    ∃ rates q, Reading.Evidence t rates d.drawing.solid.motion.Weak q

theorem template :
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ v, Physical v (register v) (f (encode v)) := by
  obtain ⟨b,p,l,t⟩ := verified.apply
  obtain ⟨f,h,e⟩ := Source.emit (output_fast b).emit
  refine ⟨f,h,fun v => ?_⟩
  obtain ⟨a⟩ := t b p le_rfl v
  exact ⟨a.supplied,(e v).symm,⟨(generated p l v).valid.table.shape⟩,a.forward,_,_,a.block⟩

end
end Bloom.OnceGeo

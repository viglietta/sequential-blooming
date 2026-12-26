import Blooming.OnceLogicSource
import Blooming.OnceGeoResult

namespace Bloom.Once
open Complexity Search

def Wins {n : Nat} (d : Target.Drawing n) (mode : Mode) :=
  Motion.Success (only (legal d.solid mode))

theorem active {n : Nat} (G : Compact.Net n) : OnceGeo.Active (Switch.fixed G) := by
  simp only [OnceGeo.Active, Switch.fixed, Switch.pad, Switch.width, List.ofFn_succ,
    List.take_succ_cons, List.take_zero]
  exact ⟨rfl,rfl⟩

theorem reduction (L : Language) (h : InNP L) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w,
      ∃ n, ∃ d : Angular.Supplied (n+16), d.drawing.word = f w ∧
        Nonempty (Plan.Shape (n:=n) d.drawing.solid) ∧
        ∀ mode, L w ↔ Wins d.drawing mode := by
  obtain ⟨k,G,fast,correct⟩ := Source.reduction L h
  obtain ⟨g,time,shape⟩ := OnceGeo.reduce
  refine ⟨_,time.comp fast,fun w => ?_⟩
  obtain ⟨d,e,s,yes⟩ := shape (Switch.fixed (G w)) (active (G w))
  exact ⟨_,d,e,s,fun m => (correct w).trans (yes m).symm⟩

end Bloom.Once

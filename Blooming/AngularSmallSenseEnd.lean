import Blooming.AngularSmallSenseProbes
import Blooming.AngularSmallSeedEnd
import Blooming.EmitPlaneUniform

namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}
open Compact

def panel (c : ℚ) (v : Fixed) := Reference.triangle (digits c v)

theorem folded (v : Fixed) (x : stages v) (i : Fin (size v)) :
    fractions v (code v x) i = (bit (!x (idx (.inr i))):ℝ) := unfolded _ _ _

theorem emitted (c : ℚ) (v : Fixed) :
    (Forge.output c v).lower = lowCap c v ∧
    (Forge.output c v).upper = highCap c v ∧
    ∀ i, (Forge.output c v).item i = ridge c (panel c v) ⟨v,i⟩ := by
  exact ⟨rfl,rfl,fun _ => rfl⟩

theorem generated_block (h : Fine c L) (v : Fixed)
    (s : (Forge.output c v).planes.Positive) {y : stages v → ℝ}
    (test : PhysicalTest.Decoded (register v) s.body)
    (g : Holds h v (panel c v) s.body) (b : Samples h v (panel c v) s.body y) :
    Reading.Evidence (register v) (rates h.pos v) s.body.motion.Weak y :=
  block h s.input (Reference.triangle_ok _) test g b

def realization (h : Fine c L) (v : Fixed)
    (s : (Forge.output c v).planes.Positive) {y : stages v → ℝ}
    (test : PhysicalTest.Decoded (register v) s.body)
    (g : Holds h v (panel c v) s.body) (b : Samples h v (panel c v) s.body y)
    (fw : Route.Forward (register v) s.body.motion.Strict)
    (branch : Plan.Measured (register v) (stop v.b) (spare v.m v.G.length)
      (finalBits v.G v.a v.b) (rates h.pos v) s.body (Angular.timeAt v s.table)) :
    Physical v (Forge.output c v).planes :=
  (Forge.output_profile h.pos h.limit v).physical s fw (rates h.pos v) y
    (generated_block h v s test g b) branch

end
end Bloom.Angular.Sense

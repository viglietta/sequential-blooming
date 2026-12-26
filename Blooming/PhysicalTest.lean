import Blooming.PhysicalTestFan
import Blooming.PhysicalTestSamples
import Blooming.Root

namespace Bloom.PhysicalTest
noncomputable section
open Spatial Reading

variable {m : ℕ} {A : Type} [DecidableEq A]
variable {t : Logic.Test m A} {d : Solid (Logic.N t + 16)}
variable {v : Point} {τ ε : ℝ}

structure Decoded (t : Logic.Test m A) (d : Solid (Logic.N t + 16)) : Prop where
  rows : ∀ {x y}, Motion.Arc d.motion.Weak x y →
    Trace.Permitted (Setting t x) (Setting t y)
  high : ∀ {x y}, Motion.Arc d.motion.Weak x y → Trace.admissible (Setting t x) = true →
    Setting t x .P = false → Setting t x .C = false →
    Trace.Opens (Setting t x) (Setting t y) .B → Setting t x .V = false
  barrier : ∀ {x y}, Motion.Arc d.motion.Weak x y → Trace.Prep (Setting t x) →
    ¬ Trace.Opens (Setting t x) (Setting t y) .V
  approachQ : ∀ {x y}, Motion.Arc d.motion.Weak x y → Trace.Prep (Setting t x) →
    Trace.StartTest (Setting t x) (Setting t y) → Setting t x .Q = true

theorem decode (rad : Radius v τ ε) (input : d.Input)
    (g : OrderCover v τ ε t d) (p : TriangleCover v τ ε t d) : Decoded t d :=
  ⟨rows rad input g,high rad input g p,barrier rad input p,approachQ rad input p⟩

theorem uniform_tests :
    ∃ (v : Point) (τ ε : ℝ), Cert.Ref.Tangent.Zero v ∧ Cert.Brackets Cert.Ref.bounds v ∧
      0 < τ ∧ τ < 1 ∧ 0 < ε ∧ (∀ k : Fin 5, Band v τ (tower k)) ∧
      ∀ {m : ℕ} {A : Type} [DecidableEq A] (t : Logic.Test m A)
        (d : Solid (Logic.N t + 16)), d.Input →
        OrderCover v τ ε t d → TriangleCover v τ ε t d → Decoded t d := by
  obtain ⟨v,z,box,_⟩ := Cert.Ref.Tangent.certified
  obtain ⟨τ,ε,l,u,h,b,rad⟩ := localized box
  exact ⟨v,τ,ε,z,box,l,u,h,fun k => b _ (tower_mem k),fun _ _ input => decode rad input⟩

end
end Bloom.PhysicalTest

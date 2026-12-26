import Blooming.PhysicalTestRows

namespace Bloom.PhysicalTest
noncomputable section
open Spatial Reading

def tower (k : Fin 5) : Cert.Ref.Barrier :=
  Cert.Ref.barriers[k.val]'(by rw [Cert.Ref.barriers_ok.1];exact k.isLt)

theorem tower_mem (k : Fin 5) : tower k ∈ Cert.Ref.barriers := List.getElem_mem _

variable {m : ℕ} {A : Type} [DecidableEq A] {t : Logic.Test m A}
variable {v : Point} {τ ε : ℝ}
variable {d : Solid (Logic.N t + 16)} {x y : Positions t} {i : Trace.Flag}

def Block (v : Point) (τ ε : ℝ) (t : Logic.Test m A)
    (d : Solid (Logic.N t + 16)) (x : Positions t) (i : Trace.Flag) (k : Fin 5) : Prop :=
  Witness d x (Pattern.flag t i) ε (patch (window v (tower k)).row τ)

theorem Block.prevents {k : Fin 5} (g : Block v τ ε t d x i k)
    (rad : Radius v τ ε) (input : d.Input) (arc : Motion.Arc d.motion.Weak x y) :
    ¬ Trace.Opens (Setting t x) (Setting t y) i :=
  fun op => rad.triangle input (tower_mem k) g (opened arc op)

structure TriangleCover (v : Point) (τ ε : ℝ) (t : Logic.Test m A)
    (d : Solid (Logic.N t + 16)) : Prop where
  high : ∀ x, Trace.admissible (Setting t x) = true → Trace.blocked (Setting t x) .B = false →
    Setting t x .P = false → Setting t x .C = false → Setting t x .B = false →
    Setting t x .V = true →
    Block v τ ε t d x .B (if Setting t x .Q then 3 else 2)
  barrier : ∀ x, Trace.Prep (Setting t x) → Block v τ ε t d x .V 4
  low : ∀ x, Trace.Prep (Setting t x) → Setting t x .Q = false →
    Block v τ ε t d x .C 0 ∧ Block v τ ε t d x .P 1

theorem high (rad : Radius v τ ε) (input : d.Input) (g : OrderCover v τ ε t d)
    (p : TriangleCover v τ ε t d)
    (arc : Motion.Arc d.motion.Weak x y) (adm : Trace.admissible (Setting t x) = true)
    (hp : Setting t x .P = false) (hc : Setting t x .C = false)
    (op : Trace.Opens (Setting t x) (Setting t y) .B) : Setting t x .V = false := by
  cases eq : Setting t x .V with
  | false => rfl
  | true =>
    have h := p.high x adm (available rad input g arc op) hp hc op.1 eq
    exact False.elim (h.prevents rad input arc op)

theorem barrier (rad : Radius v τ ε) (input : d.Input) (p : TriangleCover v τ ε t d)
    (arc : Motion.Arc d.motion.Weak x y) (prep : Trace.Prep (Setting t x)) :
    ¬ Trace.Opens (Setting t x) (Setting t y) .V :=
  (p.barrier x prep).prevents rad input arc

theorem approachQ (rad : Radius v τ ε) (input : d.Input) (p : TriangleCover v τ ε t d)
    (arc : Motion.Arc d.motion.Weak x y) (prep : Trace.Prep (Setting t x))
    (start : Trace.StartTest (Setting t x) (Setting t y)) : Setting t x .Q = true := by
  cases eq : Setting t x .Q with
  | true => rfl
  | false =>
    obtain ⟨c,a⟩ := p.low x prep eq
    exact False.elim (start.elim (c.prevents rad input arc) (a.prevents rad input arc))

end
end Bloom.PhysicalTest

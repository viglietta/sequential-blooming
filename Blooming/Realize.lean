import Blooming.RealizeUniform
import Blooming.RealizeFanAxes
import Blooming.PhysicalLock

namespace Bloom.Realize
noncomputable section
open Spatial Reading PhysicalTest Logic MachineGraph
variable {m : Nat} {A : Type} [DecidableEq A] {t : Test m A} {d : Solid (N t+16)}
    {s : Plan.Table (n:=N t) d} {r : Rates} {q : Positions t → ℝ} {a c : ℝ}

theorem Uniform.decoded (h : Uniform ⟨_,d,s⟩) : Decoded t d := by
  let D : Data := ⟨_,d,s⟩
  have denied {x y : Positions t} {i : Trace.Flag} (arc : Motion.Arc d.motion.Weak x y)
      (u : Stops D (Setting t x) i) (op : Trace.Opens (Setting t x) (Setting t y) i) : False :=
    Stops.denied (D:=D) (x:=x) u (opened arc op)
  refine ⟨fun arc => Realize.rows h.order arc,?_,?_,?_⟩
  · intro x y arc _ p b op
    cases e : Setting t x .V with
    | false => rfl
    | true => exact False.elim (denied arc ((h.fan _).high p b e) op)
  · intro x y arc prep
    exact denied arc ((h.fan _).barrier prep)
  · intro x y arc prep test
    cases e : Setting t x .Q with
    | true => rfl
    | false =>
      obtain ⟨m,n⟩ := (h.fan _).low prep e
      exact False.elim (test.elim (denied arc m) (denied arc n))

theorem Uniform.evidence (h : Uniform ⟨_,d,s⟩)
    (tiny : Scale.Small (scaleBudget t:ℝ) c a) (locks : PhysicalLock.Pins a t d)
    (probes : PhysicalLock.Probes t d r q) : Evidence t r d.motion.Weak q :=
  PhysicalLock.evidence s.input tiny h.decoded locks probes

theorem Uniform.reduction (h : Uniform ⟨_,d,s⟩)
    (tiny : Scale.Small (scaleBudget t:ℝ) c a) (locks : PhysicalLock.Pins a t d)
    (probes : PhysicalLock.Probes t d r q) {adj : Word m → Word m → Prop} {start finish : Word m}
    (graph : Graph t adj start finish) (forward : Route.Forward t d.motion.Strict) :
    (Walk adj start finish ↔ Motion.Success d.motion.Strict) ∧
    (Motion.Success d.motion.Strict ↔ Motion.Success d.motion.Weak) := by
  obtain ⟨p,u,z⟩ := equivalence graph (Route.deployment t forward)
    (barriers graph.bounds (h.evidence tiny locks probes)) d.safe
  exact ⟨p.trans u,z⟩

end
end Bloom.Realize

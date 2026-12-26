import Blooming.Route
import Blooming.Reading
import Blooming.Target

namespace Bloom.Family
open Target Spatial Search Logic
noncomputable section
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)

structure Surface where
  body : Solid (N t + 16)
  packet : Packet (N t + 16)
  vertices : List Target.PointQ
  exactList : ∀ x, x ∈ vertices.map Target.real ↔ body.vertex x
  correct : Represents packet body
  input : body.Input
  forward : Route.Forward t body.motion.Strict
  trial : State m A
  finalPairs : Route.Checks t (Route.backwards body) trial trial
  rates : Reading.Rates
  tipHeight : Route.Sites t → ℝ
  measured : Reading.Evidence t rates body.motion.Weak tipHeight

variable {t}
def Surface.drawing (x : Surface t) : Drawing (N t + 16) :=
  ⟨x.body,x.packet,x.vertices,x.exactList,x.correct,x.input,Route.net t x.trial x.finalPairs⟩

def Surface.transfer (x : Surface t) (h : Bounds t) : Transfer t x.drawing :=
  ⟨Route.deployment t x.forward,Reading.barriers h x.measured⟩

theorem local_iff {adj : Word m → Word m → Prop} {s f : Word m}
    (graph : Graph t adj s f) (x : Surface t) (mode : Mode) :
    Walk adj s f ↔ Wins x.drawing mode :=
  (walk_iff_edits graph).trans (answer (x.transfer graph.bounds) graph mode)

open MachineGraph
def Produce : Prop :=
  ∀ (M : Complexity.Machine) (c k : Nat),
    Bridge.TapeSpace.Fits M (Complexity.powerBound c k) →
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ w, ∃ x : Surface (tests M c k w), x.drawing.word = f w

theorem compiler (h : Produce) : Target.Compiler := by
  intro M c k fit
  obtain ⟨f,p,u⟩ := h M c k fit
  refine ⟨f,p,fun w => ?_⟩
  obtain ⟨x,e⟩ := u w
  exact ⟨_,x.drawing,e,⟨x.transfer (programGraph ..).bounds⟩⟩

theorem hard (h : Produce) (mode : Mode) : Target.Hard mode :=
  hardness (compiler h) mode

theorem long {k : Nat} (x : Surface (Long.test k)) {l : Nat}
    (p : Count (Motion.Arc x.body.motion.Weak) (fee (Pattern.coord (Long.test k) .z))
      (folded _) (flat _) l) : 2^k+1 ≤ l :=
  Target.long (x.transfer (Long.graph k).bounds).block _ (fun _ => rfl) p

end
end Bloom.Family

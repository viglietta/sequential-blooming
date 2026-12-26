import Blooming.OneGap
import Blooming.SearchUpper

namespace Bloom.Final
open Spatial Target Logic Search
noncomputable section
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)

structure Construction where
  body : Solid (N t+16)
  packet : Packet (N t+16)
  vertices : List PointQ
  exactList : ∀ x, x ∈ vertices.map Target.real ↔ body.vertex x
  correct : Represents packet body
  input : body.Input
  forward : Route.Forward t body.motion.Strict
  before : ∀ y, Exit t y → Route.Turns t body.motion.Strict y Route.read Route.prefixTurns
  cross : ∀ x y, Entry t x → Exit t y → Route.CrossCheck t body x y
  rates : Reading.Rates
  height : Route.Sites t → ℝ
  measured : Reading.Evidence t rates body.motion.Weak height

variable {t}
def Construction.word (a : Construction t) := code a.packet a.vertices

theorem Construction.net (a : Construction t) {s f : Word m} {adj : Word m → Word m → Prop}
    (g : Graph t adj s f) : a.body.Net := by
  obtain ⟨⟨x,h⟩,y,k⟩ := Route.witnesses t g
  exact Route.only_C t a.forward h k (a.before y k) (a.cross x y h k)

theorem Construction.realizes (a : Construction t) {s f : Word m}
    {adj : Word m → Word m → Prop} (g : Graph t adj s f) :
    ∃ d : Drawing (N t+16), d.word = a.word ∧ Nonempty (Transfer t d) := by
  let d : Drawing (N t+16) :=
    ⟨a.body,a.packet,a.vertices,a.exactList,a.correct,a.input,a.net g⟩
  exact ⟨d,rfl,⟨Route.deployment t a.forward,Reading.barriers g.bounds a.measured⟩⟩

open MachineGraph
def Geometry : Prop :=
  ∀ (M : Complexity.Machine) (c k : Nat),
    Bridge.TapeSpace.Fits M (Complexity.powerBound c k) →
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ w, ∃ a : Construction (tests M c k w), a.word = f w

theorem reduction (geo : Geometry) : Target.Compiler := by
  intro M c k fit
  obtain ⟨f,p,u⟩ := geo M c k fit
  refine ⟨f,p,fun w => ?_⟩
  obtain ⟨a,e⟩ := u w
  obtain ⟨d,v,j⟩ := a.realizes (programGraph ..)
  exact ⟨_,d,v.trans e,j⟩

theorem hardness (geo : Geometry) (mode : Mode) : Hard mode :=
  Target.hardness (reduction geo) mode

theorem conditional (geo : Geometry) (decision : Binary.RealProcedure) : Target.Goal :=
  Target.conditional (reduction geo) (Binary.upper decision)

end
end Bloom.Final

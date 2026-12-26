import Blooming.CornerInput
import Blooming.PlanConclusion
import Blooming.AngleFraction

namespace Bloom.Angular
open Spatial Search Target Bridge Compact Compact.Emit
open ConvexUnfolding.SectionE.RegisteredPairMaps
noncomputable section

structure Supplied (n : Nat) where
  drawing : Drawing n
  index : Fin n
  stop : ℚ
  whenPaused : Time
  interior : 0 < whenPaused.val ∧ whenPaused.val < 1
  proper : 0 < stop ∧ stop < 1
  angle : ∀ x, drawing.solid.action.act index whenPaused x =
    AngleFraction.atAngle (drawing.solid.hinge index) stop x
  sequence : List (Fin n)
  valid : Plan.Runs drawing.solid index whenPaused
    (time.rest (folded _)) (time.rest (flat _)) sequence

def Supplied.word {n} (a : Supplied n) :=
  Complexity.pairWords a.drawing.word (Plan.label a.index a.stop a.sequence)

def Supplied.optimal {n} (a : Supplied n) :=
  ∀ l, a.drawing.solid.Segments (time.rest (folded _)) (time.rest (flat _)) l →
    a.sequence.length ≤ l

def Member (mode : Mode) : Prop :=
  ∃ L : Complexity.Language, TapeSpace.InPSPACE L ∧
    ∀ {j}, ∀ d : Supplied j, L d.word ↔ Wins d.drawing mode

def Hard (mode : Mode) : Prop :=
  ∀ L : Complexity.Language, TapeSpace.InPSPACE L →
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ w, ∃ j, ∃ d : Supplied j, d.word = f w ∧ d.optimal ∧ (L w ↔ Wins d.drawing mode)

def Goal := ∀ mode, Member mode ∧ Hard mode

theorem member {mode : Mode} (h : Target.Member mode) : Member mode := by
  obtain ⟨L,p,a⟩ := h
  refine ⟨_,Plan.forget p,fun {j} d => ?_⟩
  simpa only [Supplied.word,firstWord_pair] using a d.drawing

variable (v : Fixed)
abbrev ready := final_prepared v.G v.a v.b v.ha v.hb
abbrev rules := graph v.G v.a v.b v.ha v.hb
abbrev timeAt {d : Solid (Plan.H v)} (s : Plan.Table (n:=Logic.N (register v)) d) :=
  AngleFraction.instant s.input (rules v).bounds (ready v)

structure Construction where
  body : Solid (Plan.H v)
  table : Plan.Table (n:=Logic.N (register v)) body
  packet : Packet (Plan.H v)
  correct : Represents packet body
  forward : Route.Forward (register v) body.motion.Strict
  rates : Reading.Rates
  height : Route.Sites (register v) → ℝ
  block : Reading.Evidence (register v) rates body.motion.Weak height
  small : (Spare.weight (register v) (spare v.m v.G.length) : ℝ) *
    (AngleFraction.selectorTangent (register v) body)^2 ≤ 1/4
  branch : Plan.Measured (register v) (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b)
    rates body (timeAt v table)

namespace Construction
variable {v} (s : Construction v)

theorem runs :
    Plan.Runs s.body (selector v.G v.a v.b) (timeAt v s.table)
      (time.rest (folded _)) (time.rest (flat _)) (instructions v.G v.a v.b) := by
  obtain ⟨⟨_,e⟩,_⟩ := Route.witnesses _ (rules v)
  exact AngleFraction.certificate s.table.input (rules v).bounds (ready v) e
    s.table.fixed s.forward s.small s.branch

def drawing : Drawing (Plan.H v) :=
  ⟨s.body,s.packet,s.table.shape.points,s.table.shape.exactList,s.correct,
    s.table.input,s.runs.paused.net⟩

def supplied : Supplied (Plan.H v) where
  drawing := s.drawing
  index := selector v.G v.a v.b
  stop := Compact.fraction v.G v.a v.b
  whenPaused := timeAt v s.table
  interior := (AngleFraction.exact_angle s.table.input (rules v).bounds (ready v)).1
  proper := by
    have a := fraction_ok v.G v.a v.b v.ha v.hb
    exact_mod_cast a
  angle := (AngleFraction.exact_angle s.table.input (rules v).bounds (ready v)).2.2.2
  sequence := instructions v.G v.a v.b
  valid := s.runs

theorem optimal : s.supplied.optimal :=
  (shortest _ _ _ v.ha v.hb s.body s.rates s.height s.block s.supplied.interior
    s.runs.paused).2.2

def realizes : Transfer (register v) s.drawing :=
  ⟨Route.deployment _ s.forward,Reading.barriers (rules v).bounds s.block⟩

theorem answer (mode : Mode) :
    SingleCut.Reach (reversal v.G) v.a v.b ↔ Wins s.supplied.drawing mode :=
  (reach_iff v.G v.a v.b v.ha v.hb).trans (Target.answer s.realizes (rules v) mode)

end Construction

def Numerical :=
  ∃ g : Complexity.Word → Complexity.Word, Complexity.PolyTime g ∧
    ∀ i : NCLWord.Input, ∃ a : Construction (fixed i), a.supplied.word = g (output (fixed i))

theorem reduction (geo : Numerical) (A : Complexity.Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Complexity.Word → Complexity.Word, Complexity.PolyTime f ∧
      ∀ w, ∃ n, ∃ d : Supplied (n+16), d.word = f w ∧ d.optimal ∧
        Nonempty (Plan.Shape (n:=n) d.drawing.solid) ∧
        d.sequence.length = n+17 ∧ ∀ mode, A w ↔ Wins d.drawing mode := by
  obtain ⟨g,fast,build⟩ := geo
  obtain ⟨u,tu,code⟩ := from_marked
  obtain ⟨i,time,reach⟩ := Latch.fixed_source A h
  refine ⟨_,fast.comp (tu.comp time),fun w => ?_⟩
  obtain ⟨a,e⟩ := build (i w)
  refine ⟨_,a.supplied,e.trans (congrArg g (code _).symm),a.optimal,⟨a.table.shape⟩,
    (Plan.instructions_size _).2.1,fun mode => (reach w).trans (a.answer mode)⟩

theorem hard (geo : Numerical) (mode : Mode) : Hard mode := by
  intro L h
  obtain ⟨f,t,r⟩ := reduction geo L h
  refine ⟨_,t,fun w => ?_⟩
  obtain ⟨_,d,e,o,_,_,a⟩ := r w
  exact ⟨_,d,e,o,a mode⟩

theorem bare (geo : Numerical) (mode : Mode) : Target.Hard mode := by
  intro A h
  obtain ⟨f,t,r⟩ := reduction geo A h
  refine ⟨_,firstWord_polyTime.comp t,fun w => ?_⟩
  obtain ⟨n,d,e,_,_,_,a⟩ := r w
  refine ⟨_,d.drawing,?_,a mode⟩
  simpa only [Supplied.word, firstWord_pair, Function.comp_apply] using
    congrArg firstWord e

theorem complete (geo : Numerical) (arith : TapeSpace.InPSPACE Search.Binary.Language) :
    Goal ∧ Target.Goal := by
  have u := Search.Binary.upper_of_single arith
  exact ⟨fun m => ⟨member (u m),hard geo m⟩,fun m => ⟨u m,bare geo m⟩⟩

end
end Bloom.Angular

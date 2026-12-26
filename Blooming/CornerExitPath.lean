import Blooming.CornerExitGate
import Blooming.CornerExitOpening
import Blooming.CornerApproach
import Blooming.EmitPlaneExitSafe

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace Transit.GateV
open Spatial.Panel (place)
open EmitPlane.Instrument.Forge
open EmitPlane.Reference (truth)
open Contact (edgeScore)

def GoodLow (x : Sample) :=
  ∀ p, Fixed x state p → Contact.signedA x p 22 < 0 → Contact.signedA x p 23 < 0 →
    ∀ t : Time, Contact.lowOK x (put p (x.specimen.index .V) t)

theorem tips (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, GoodLow (X i) → ∀ p, Fixed (X i) state p → Primed v (X i) p →
      TipsAt (X i) p .V := by
  filter_upwards [high_pass h box] with i e l p s b t _ y z hy hz
  rcases hz with hz|hz
  · exact Contact.low_safe (l p s b.2.2.1 b.2.2.2 t) y z hy hz
  let x := X i
  let r := put p (x.specimen.index .V) t
  have op : r (Contact.high x) = time.finish := by
    have ne : Contact.high x ≠ x.specimen.index .V := by simp [Contact.high,Data.index]
    simp only [r,put]
    split
    · contradiction
    exact s .B
  have f : 0 < (shadow v).val (place (body x) r y.face y.p) := e p s b y hy t
  rw [shadow_eq,neg_pos] at f
  have eq : z.face = Contact.headB x := hz
  obtain ⟨g,d⟩ := Contact.deployedB (v:=v) (p:=z.p) (by rw [← eq]; exact z.mem) op
  intro hit
  change place (body x) r y.face y.p = place (body x) r z.face z.p at hit
  erw [hit,eq,edgeScore,d,mul_zero,add_zero] at f
  exact f.not_ge g

theorem next_state : Trace.toggle Route.work .R = state := by funext i; cases i <;> rfl

theorem after_r (x : Sample) (y : RegisterState (register x.input)) :
    put (time.rest (Route.set (register x.input) Route.work y)) (x.specimen.index .R) time.finish =
      time.rest (Route.set (register x.input) state y) := by
  rw [← next_state,flag_step]
  funext i
  change put _ (flag (register x.input) .R) _ _ = _
  by_cases e : i = flag (register x.input) .R
  · subst i
    simp [put,Clock.rest,toggle,Route.set]
    intro z
    cases z
  simp [put,Clock.rest,toggle,e]

theorem combine (w : GateR.state = Route.work)
    (r : ∀ p, Fixed x GateR.state p → TipsAt x p .R → Safe x p .R)
    (v : ∀ p, Fixed x state p → TipsAt x p .V → Safe x p .V)
    (a : ExitTips x) (b : Accuracy.Release.EndState x)
    (d : ∀ p, Fixed x state p → Primed truth x p → TipsAt x p .V) : ExitOK x := by
  rw [w] at r
  intro y hy
  have g := b y hy
  rw [after_r] at g
  simp only [Route.depart,Route.Turns,next_state]
  exact ⟨standard rfl (r _ (set_fixed x _ y) (a y hy)),
    standard rfl (v _ (set_fixed x _ y) (d _ (set_fixed x _ y) g)),trivial⟩

end Transit.GateV
end Finish
end
end Bloom.Plan.MeshCert

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open MeshCert MeshCert.Finish.Transit Filter

theorem exit_from (u : Stable GateV.GoodLow) : Stable ExitOK := by
  intro c X g
  filter_upwards [GateR.cleared g.past g.box, GateV.cleared g.past g.box, flights.eventual g,
    Accuracy.Release.exit_tips g,Accuracy.Release.ready g, GateV.tips g.past g.box,u g]
    with i r v f a b d l
  exact GateV.combine (by funext j;cases j <;> rfl) r (v f.1.2.1) a b (d l)
end Bloom.Plan.EmitPlane.Instrument.Forge

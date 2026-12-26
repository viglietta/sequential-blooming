import Blooming.EmitPlaneSixComplete
import Blooming.PanelFour
import Blooming.EmitPlaneTrend

namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact Compact.Emit Angular
open Spatial Pattern
open MeshCert.Contact (Four Reduced)
open Filter Topology
noncomputable section

abbrev chosen (v : Fixed) := loaded (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b)
abbrev current (x : MeshCert.Sample) := timeAt x.input x.valid.table
abbrev allowed (v : Fixed) (p : Reading.Phase) (z : Time) :=
  Good (register v) (stop v.b) (spare v.m v.G.length) (finalBits v.G v.a v.b) p z.val

def Approach (x : MeshCert.Sample) :=
  allowed x.input .entry (current x) →
    SweepTests (register x.input) x.valid.body (current x) (chosen x.input)
      Route.read Route.arrive

def push (v : Fixed) (b : Logic.State (v.m+2) (Aux v.m v.G.length)) (i : Slot (v.m+2) (Aux v.m v.G.length))
    (u : Time) :=
  Solid.put (time.rest (Route.set (register v) Route.work b)) (coord (register v) i) u

def Continue (x : MeshCert.Sample) :=
  ∀ z : Time, (current x).val < z.val → allowed x.input .ordinary z →
    Four x (push x.input (chosen x.input) .z z)

def Through (x : MeshCert.Sample) :=
  let t := register x.input
  ∀ b i, Logic.Ordinary t b →
    Logic.Ordinary t (view t (toggle (Route.set t Route.work b) (coord t i))).bits →
    ∀ z, Four x (push x.input b i z)

variable {x : MeshCert.Sample}

theorem push_ok {v : Fixed} {b : Logic.State (v.m+2) (Aux v.m v.G.length)}
    {i : Slot (v.m+2) (Aux v.m v.G.length)} {z : Time} (j : Trace.Flag) :
    push v b i z (flag (register v) j) = if Route.work j then Spatial.time.finish else Spatial.time.start := by
  simp [push,Solid.put,Clock.rest,Route.set]

theorem through (w : Reduced x) (h : Through x) :
    Route.Shift (register x.input) x.valid.body := by
  intro b i e p t
  exact w _ push_ok (h b i e p t)

theorem paused (w : Reduced x) (g : Flights x)
    (fw : Route.Forward (register x.input) x.valid.body.motion.Strict)
    (app : Approach x) (rel : Continue x) : Paused x := by
  have a := x.profile.real_angle x.valid
  obtain ⟨⟨r,e⟩,_⟩ := Route.witnesses _ (rules x.input)
  obtain ⟨_,m⟩ := g.1.2.2.1
  constructor
  · exact inherit_turns _ x.valid.table.fixed ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (fw.approach r e)
      (app ((a _ le_rfl).2 rfl))
  apply (split_time _ _).mpr
  intro z lo _
  have j := rel z lo (a z lo.le).1
  have op (f : Trace.Flag) :
      time.rest (Route.set (register x.input) Route.work (chosen x.input)) (flag (register x.input) f) =
        if Route.work f then Spatial.time.finish else Spatial.time.start := by
    simp [Route.set,Clock.rest]
  exact m.atTime (time.rest (Route.set (register x.input) Route.work (chosen x.input)))
    (slotNum (register x.input) .z) (op .Q) (op .guard) (t:=z)
    (w (push x.input (chosen x.input) .z z) push_ok j)

end
end Bloom.Plan.EmitPlane.Instrument.Forge

import Blooming.AngularSmallSenseInterpolation
import Blooming.AngularSmallSenseDock
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

open Trace (Compute)
variable {r : stages x.input} {i : Fin (dim x)}

def registerTip (z : ℚ) (x : Sample) (r : stages x.input) :=
  Local.height x (Trial.base z x.input) (time.rest r) 4

structure Indicators (f : Angular.Sense.Fine z (allowance z))
    (x : Sample) (u : Fin (dim x) → Time) : Prop where
  upper : UpperSite22 x (Trial.base z x.input) u
  error : -Local.height x (Trial.base z x.input) u 4 ≤ sizeError z x.input (allowance z) →
    ∃ C, |C - (rates f.pos x.input).c₀| ≤ allowance z * nu (cap x.input) (τ z x.input) ∧
      PhysicalLock.Upper (body x) u (Local.height x (Trial.base z x.input) u 4)
        (shade x (Trial.base z x.input) u 4) C
  tip : TipData f x.input (Angular.Sense.panel z x.input)
    (remaining (v:=x.input) u) (Local.height x (Trial.base z x.input) u 4)
    (shade x (Trial.base z x.input) u 4)

structure Bench (f : Angular.Sense.Fine z (allowance z)) (x : Sample) : Prop where
  large : 2000000000 ≤ allowance z
  sig : Signal z x.input (Angular.Sense.panel z x.input) x.axes (body x)
  box : Local.Box x
  high : UpperBox x
  work : ∀ {u}, Station x u → Work f x u
  monitor : ∀ {u}, Station x u → guardedAt x u = 1 → Indicators f x u

namespace Bench
variable (m : Bench f x)
include m

theorem remove (k : Compute (Angular.Sense.flags x.input r)) :
    Angular.Sense.closed f x.input (Angular.Sense.panel z x.input)
      (Angular.Sense.code x.input r) (body x) r (Angular.Sense.on x.input .guard) := by
  obtain ⟨s,g,d⟩ := station_frozen (x:=x) k
  exact (m.work s).closed_at m.large m.sig d m.box g time.finish (time.endpoint _ _)

theorem recorded (k : Compute (Angular.Sense.flags x.input r)) :
    TipData f x.input (Angular.Sense.panel z x.input)
      (fractions x.input (Angular.Sense.code x.input r)) (registerTip z x r)
      (shade x (Trial.base z x.input) (time.rest r) 4) := by
  have d := (m.monitor (station_rest k) (guard_rest k)).tip
  erw [data_rest] at d
  exact d

theorem safe_record (k : Compute (Angular.Sense.flags x.input r)) :
    -(registerTip z x r) ≤ sizeError z x.input (allowance z) := by
  have j : |registerTip z x r| ≤ travel z x.input :=
    q_bound (graph x.input).bounds ((m.recorded k).decoded (Reference.triangle_ok _))
  unfold sizeError
  linarith only [abs_le.mp j,f.unit x.input]

theorem read (k : Compute (Angular.Sense.flags x.input (Bloom.toggle r i))) :
    Nonempty (Snap f x.input (Angular.Sense.panel z x.input) (body x) r i .ordinary
      (Angular.Sense.code x.input (Bloom.toggle r i)) (registerTip z x (Bloom.toggle r i))) := by
  have j := station_rest (x:=x) k
  have o := guard_rest (x:=x) k
  have d := m.work j
  have b := m.monitor j o
  have l := d.left_read m.large m.sig (data_rest _ _) o
  have a := d.right_read m.large m.sig (data_rest _ _) o
  have w := d.pair m.large m.sig (data_rest _ _) m.box o
  obtain ⟨c,e,p⟩ := b.error (m.safe_record k)
  refine ⟨⟨_,c,_,_,0,0,m.recorded k,e,l,a,And.intro rfl rfl,
    ⟨time.finish,?_⟩,⟨time.finish,?_⟩,fun _ => ⟨time.finish,?_⟩⟩⟩
  · erw [show drop 0 0 = 0 by simp [drop],sub_zero,time.endpoint]
    exact w.1
  · erw [time.endpoint]
    exact w.2
  erw [time.endpoint]
  exact p

theorem trajectory (k : Compute (Angular.Sense.flags x.input r))
    (l : Compute (Angular.Sense.flags x.input (Bloom.toggle r i))) :
    Nonempty (Track f x.input (Angular.Sense.panel z x.input) (body x) r i
      (registerTip z x r) (registerTip z x (Bloom.toggle r i))) := by
  have indicators (t : Time) : Indicators f x (time.sweep r i t) :=
    m.monitor (station_move k l t).1 (station_move k l t).2
  let s : Dock.Survey x r i z := ⟨phase,phase_cont,fun u => (indicators (phase u)).upper⟩
  have safe (u : ℝ) : -s.q u ≤ sizeError z x.input (allowance z) :=
    at_safe f r i (phase u) (m.recorded k) (m.recorded l) (indicators _).tip
  obtain ⟨g,hq,hg⟩ := s.geometry f m.large m.high (fun u _ => safe u)
  refine ⟨⟨g,?_,?_,fun u => remaining (v:=x.input) (time.sweep r i (phase u)),?_⟩⟩
  · rw [hq]
    change Local.height x _ (time.sweep r i (phase 0)) 4 = _
    rw [phase_start,time.initial]
    rfl
  · rw [hq]
    change Local.height x _ (time.sweep r i (phase 1)) 4 = _
    rw [phase_end,time.endpoint]
    rfl
  intro u _
  rw [hq,hg]
  exact (indicators (phase u)).tip

end Bench
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.AngularSmallSenseReadout
import Blooming.PanelPitch
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

open Trace (Flag Compute)

structure Station (x : Sample) (u : Fin (dim x) → Time) : Prop where
  view : Trend.Viewing x u
  base : Base x u
  top : u (x.specimen.index .B) = time.finish

theorem data_rest (v : Compact.Emit.Fixed) (r : stages v) :
    remaining (v:=v) (time.rest r) = fractions v (Angular.Sense.code v r) := by
  funext i
  rw [Angular.Sense.folded]
  unfold remaining Spatial.Panel.hinge Clock.rest
  cases e : r (idx (.inr i)) <;> norm_num [e,time,Logic.bit]

variable {r : stages x.input} {i : Fin (dim x)}

def settled (v : Compact.Emit.Fixed) (r : stages v) :=
  Trace.Active (Angular.Sense.flags v r) ∧ Angular.Sense.flags v r .C = true ∧ Angular.Sense.flags v r .V = false ∧
    Angular.Sense.flags v r .R = false ∧ Angular.Sense.flags v r .Q = true

theorem settle (v : Compact.Emit.Fixed) {r : stages v} (k : Compute (Angular.Sense.flags v r)) : settled v r :=
  ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2.1⟩

theorem station (k : settled x.input r) (s : ∀ h : Flag, h ≠ .guard →
    u (x.specimen.index h) = time.rest r (x.specimen.index h)) : Station x u := by
  have d (h : Flag) (p : h ≠ .guard) : u (x.specimen.index h) =
      if Angular.Sense.flags x.input r h then time.finish else time.start := s h p
  obtain ⟨a,l,p⟩ := Trace.locked k.1.1 k.1.2
  refine ⟨?_,?_,?_⟩
  · unfold Trend.Viewing
    rw [d .P (by decide),d .R (by decide),d .V (by decide),d .C (by decide),
      d .Q (by decide),p,k.2.2.2.1,k.2.2.1,k.2.1,k.2.2.2.2]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · unfold Base
    rw [d .A (by decide),d .a (by decide),a,l]
    exact ⟨rfl,rfl⟩
  rw [d .B (by decide),k.1.2]
  rfl

theorem station_rest (k : Compute (Angular.Sense.flags x.input r)) : Station x (time.rest r) :=
  station (settle _ k) (fun _ _ => rfl)

theorem guard_rest (k : Compute (Angular.Sense.flags x.input r)) : guardedAt x (time.rest r) = 1 := by
  change (if Angular.Sense.flags x.input r .guard then time.finish else time.start).val = 1
  rw [k.2.2.2.2.2]
  rfl

theorem station_frozen (k : Compute (Angular.Sense.flags x.input r)) :
    Station x (time.rest (Bloom.toggle r (Angular.Sense.on x.input .guard))) ∧
    guardedAt x (time.rest (Bloom.toggle r (Angular.Sense.on x.input .guard))) = 0 ∧
    remaining (v:=x.input) (time.rest (Bloom.toggle r (Angular.Sense.on x.input .guard))) =
      fractions x.input (Angular.Sense.code x.input r) := by
  refine ⟨station (settle _ k) ?_,?_,?_⟩
  · intro h e
    change time.rest _ (Angular.Sense.on x.input h) = time.rest _ (Angular.Sense.on x.input h)
    simp only [Clock.rest,Bloom.toggle,Angular.Sense.on,Pattern.flag_eq,ite_eq_right e]
  · have g : r (Angular.Sense.on x.input .guard) = true := k.2.2.2.2.2
    change (time.rest (Bloom.toggle r (Angular.Sense.on x.input .guard)) (Angular.Sense.on x.input .guard)).val = 0
    simp [Clock.rest,Bloom.toggle,g,time]
  rw [data_rest]
  unfold Angular.Sense.code Reading.register Angular.Sense.on
  rw [Pattern.step_flag]

theorem station_move (k : Compute (Angular.Sense.flags x.input r))
    (l : Compute (Angular.Sense.flags x.input (Bloom.toggle r i))) (t : Time) :
    Station x (time.sweep r i t) ∧ guardedAt x (time.sweep r i t) = 1 := by
  have fixed (h : Flag) (e : Angular.Sense.flags x.input r h = Angular.Sense.flags x.input (Bloom.toggle r i) h) :
      time.sweep r i t (x.specimen.index h) = time.rest r (x.specimen.index h) := by
    have d : x.specimen.index h ≠ i := by
      intro u
      change r (x.specimen.index h) = Bloom.toggle r i (x.specimen.index h) at e
      rw [u] at e
      cases a : r i <;> simp [Bloom.toggle,a] at e
    exact ite_eq_right d
  have a := Trace.locked k.1.1 k.1.2
  have b := Trace.locked l.1.1 l.1.2
  have m := station_rest (x:=x) k
  constructor
  · refine ⟨?_,?_,?_⟩
    · unfold Trend.Viewing
      rw [fixed .P (a.2.2.trans b.2.2.symm),fixed .R (k.2.2.2.1.trans l.2.2.2.1.symm),
        fixed .V (k.2.2.1.trans l.2.2.1.symm),fixed .C (k.2.1.trans l.2.1.symm),
        fixed .Q (k.2.2.2.2.1.trans l.2.2.2.2.1.symm)]
      exact m.view
    · unfold Base
      rw [fixed .A (a.1.trans b.1.symm),fixed .a (a.2.1.trans b.2.1.symm)]
      exact m.base
    rw [fixed .B (k.1.2.trans l.1.2.symm)]
    exact m.top
  change (time.sweep r i t (x.specimen.index .guard)).val = 1
  rw [fixed .guard (k.2.2.2.2.2.trans l.2.2.2.2.2.symm)]
  exact guard_rest k

end
end Bloom.Plan.MeshCert.Accuracy

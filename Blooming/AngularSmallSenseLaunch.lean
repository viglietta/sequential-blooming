import Blooming.AngularSmallSenseStable
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

open Trace (Flag Prep StartTest Opens)
namespace Dock
variable {r : stages x.input} {i : Fin (dim x)} {K : ℝ} {t : Time}

structure Launch (x : Sample) (r : stages x.input) (i : Fin (dim x)) : Prop where
  prep : Prep (Angular.Sense.flags x.input r)
  test : StartTest (Angular.Sense.flags x.input r) (Angular.Sense.flags x.input (Bloom.toggle r i))
  q : Angular.Sense.flags x.input r .Q = true

theorem trigger {v : Compact.Emit.Fixed} {r : stages v} {i : Fin (size v+16)} {k : Flag}
    (op : Opens (Angular.Sense.flags v r) (Angular.Sense.flags v (Bloom.toggle r i)) k) :
    i = Angular.Sense.on v k := by
  have e : r (Angular.Sense.on v k) = false := op.1
  have b : Bloom.toggle r i (Angular.Sense.on v k) = true := op.2
  by_contra h
  simp [Bloom.toggle,Ne.symm h,e] at b

namespace Launch
variable (l : Launch x r i)
include l

theorem trigger_is : i = Angular.Sense.on x.input .C ∨ i = Angular.Sense.on x.input .P :=
  l.test.imp trigger trigger

theorem stored (t : Time) :
    remaining (v:=x.input) (time.sweep r i t) = fractions x.input (Angular.Sense.code x.input r) := by
  rw [←data_rest]
  funext j
  have e : Spatial.Panel.hinge j ≠ i := by
    rcases l.trigger_is with a|a <;> rw [a] <;> simp [Spatial.Panel.hinge,Angular.Sense.on,flag]
  unfold remaining
  simp only [Clock.sweep,ite_eq_right e]

theorem flag_value (t : Time) {j : Flag} (a : j ≠ .C) (b : j ≠ .P) :
    time.sweep r i t (x.specimen.index j) =
      if Angular.Sense.flags x.input r j then time.finish else time.start := by
  have e : x.specimen.index j ≠ i := by
    change Angular.Sense.on x.input j ≠ i
    rcases l.trigger_is with h|h <;> rw [h] <;> simp [Angular.Sense.on,a,b]
  exact ite_eq_right e

theorem original (t : Time) : Base x (time.sweep r i t) ∧
    time.sweep r i t (x.specimen.index .B) = time.finish := by
  obtain ⟨a,b,_⟩ := Trace.locked l.prep.1.1 l.prep.1.2
  unfold Base
  rw [l.flag_value t (j:=.A) (by decide) (by decide),l.flag_value t (j:=.a) (by decide) (by decide),
    l.flag_value t (j:=.B) (by decide) (by decide),a,b,l.prep.1.2]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem seated : Trend.Viewing x (center x r) := by
  have d (j : Flag) : center x r (x.specimen.index j) =
      if (if j = .R then false else if j = .C then true else Angular.Sense.flags x.input r j)
      then time.finish else time.start := by
    change time.rest (nominal x.input r) (Angular.Sense.on x.input j) = _
    simp only [Clock.rest,nominal,Angular.Sense.on,flag_eq]
    rfl
  have a := (Trace.locked l.prep.1.1 l.prep.1.2).2.2
  unfold Trend.Viewing
  rw [d .P,d .R,d .V,d .C,d .Q,a,l.prep.2.2,l.q]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem moving (m : Aligned x r i z K t) : Monitoring x z K (time.sweep r i t) :=
  ⟨⟨center x r,l.seated,m⟩,(l.original t).1,(l.original t).2⟩

theorem closed_at (t : Time) (a : Angular.Sense.flags x.input r .guard = false) :
    guardedAt x (time.sweep r i t) = 0 := by
  change (time.sweep r i t (x.specimen.index .guard)).val = 0
  rw [l.flag_value t (by decide) (by decide),a]
  rfl

theorem open_at (t : Time) (a : Angular.Sense.flags x.input r .guard = true) :
    guardedAt x (time.sweep r i t) = 1 := by
  change (time.sweep r i t (x.specimen.index .guard)).val = 1
  rw [l.flag_value t (by decide) (by decide),a]
  rfl

theorem obstruct (g : Stable f x K) (a : Angular.Sense.flags x.input r .guard = false)
    (m : Aligned x r i z K t) :
    Angular.Sense.closed f x.input (Angular.Sense.panel z x.input)
      (Angular.Sense.code x.input r) (body x) r i :=
  (g.align (l.moving m)).closed_at g.large g.sig (l.stored t) g.box (l.closed_at t a) t rfl

theorem cap (g : Stable f x K) (a : Angular.Sense.flags x.input r .guard = true)
    (m : Aligned x r i z K t) :
    TipData f x.input (Angular.Sense.panel z x.input) (fractions x.input (Angular.Sense.code x.input r))
      (Local.height x (Trial.base z x.input) (time.sweep r i t) 4)
      (shade x (Trial.base z x.input) (time.sweep r i t) 4) := by
  have h := (g.sense (l.moving m) (l.open_at t a)).tip
  rw [l.stored] at h
  exact h

end Launch
end Dock
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.EmitPlaneUpper
import Blooming.AngularSmallSenseUpper

namespace Bloom.Angular.Sense.Pass
open Logic Pattern
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Scale Reading
open Spatial (Time)
noncomputable section

variable {v : Fixed} {c : ℚ} {L : ℝ}

open Plan.MeshCert (Sample)
open Plan.MeshCert.Contact (Four signedA edgeScore stopFoot)
open Local (dim body A pos viewed)
open Spatial.Panel (gate)

variable {x : Sample} {s : Fin (dim x) → Time} {h : Fine c L}

abbrev PointL (x : Sample) (h : Fine c L) (s : Fin (dim x) → Time) :=
  Contact h x.input x.axes (body x) s (A x) (pos x 22)
    ((panel c x.input) .px) ((panel c x.input) .py) (lowCap c x.input)
abbrev PointR (x : Sample) (h : Fine c L) (s : Fin (dim x) → Time) :=
  Contact h x.input x.axes (body x) s (A x) (pos x 23)
    ((panel c x.input) .rx) ((panel c x.input) .ry) (highCap c x.input)
abbrev Upper (x : Sample) (h : Fine c L) (s : Fin (dim x) → Time) :=
  let a := Trial.base c x.input
  Transfer h x.input x.axes (body x) s (pos x 4)
    (Trial.sensor a (viewed x s 4)) (Trial.edge a (viewed x s 4))

def Slant (x : Sample) (h : Fine c L) (s : Fin (dim x) → Time) :=
  let a := Trial.base c x.input
  ∃ C, |C-(rates h.pos x.input).c₀| ≤ L * nu (cap x.input) (τ c x.input) ∧
    (edgeScore a C (stopFoot x s 4) < 0 → edgeScore a C (stopFoot x s 22) < 0)

def Test (x : Sample) (h : Fine c L) (s : Fin (dim x) → Time) :=
  gain x.input (body x) s x.axes < 0 ∧
    PointL x h s ∧ PointR x h s ∧ Upper x h s ∧ Slant x h s

theorem result (a : Test x h s) (lim : c ≤ Forge.limit) (high : 2000000000 ≤ L)
    (eq : x.seed = Forge.output c x.input) (o : (s (gate (size x.input))).val = 1)
    (w : valid c x.input (remaining (v:=x.input) s)) : Four x s := by
  obtain ⟨p,l,r,t,f⟩ := a
  have m := generated_signal h.pos h.limit eq
  have y := lower_open h high m l.position l.gap o
  have z := lower_open h high m r.position r.gap o
  refine ⟨floor_ok h x.input p y w.1,floor_ok h x.input p z w.2.1,?_⟩
  obtain ⟨C,u,k⟩ := f
  obtain ⟨lo,hi,j⟩ := score (t.upper lim high m o) w u
  exact ⟨_,C,lo,hi,j,k j⟩

end
end Bloom.Angular.Sense.Pass

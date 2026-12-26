import Blooming.AngularSmallSenseWork
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

def gapAt (x : Sample) (u : Fin (dim x) → Time) (k : ℕ) :=
  gapW x.input (body x) u (A x) (pos x k) x.axes

def probeAt (x : Sample) (u : Fin (dim x) → Time) :=
  dot x.axes.R (projectW x.input (body x) u (A x) (pos x 22))

abbrev guardedAt (x : Sample) (u : Fin (dim x) → Time) :=
  (u (Spatial.Panel.gate (size x.input))).val

namespace Work
variable (a : Work f x u) (large : 2000000000 ≤ allowance z)
    (sig : Signal z x.input (Angular.Sense.panel z x.input) x.axes (body x))
    (eq : remaining (v:=x.input) u = fractions x.input w)
include a

theorem bounds : 923 ≤ probeAt x u ∧ probeAt x u ≤ 5000 := by
  have t : Triangle (Angular.Sense.panel z x.input) := Reference.triangle_ok _
  have l := t .px rfl
  norm_num [Cert.Ref.Axes.near,Cert.Ref.Axes.tick,Cert.Box.Holds,Cert.grid] at l
  have d := a.first.position.drift
  have y := a.first.position.radial
  unfold probeAt
  exact ⟨by linarith only [l,d,f.capped x.input,
    (abs_le.mp (le_refl |dot x.axes.R (projectW x.input (body x) u (A x) (pos x 22)) -
      ((Angular.Sense.panel z x.input) .px:ℝ)|)).1,
    abs_nonneg (dot x.axes.D (projectW x.input (body x) u (A x) (pos x 22)) -
      ((Angular.Sense.panel z x.input) .py:ℝ))],(abs_le.mp y).2⟩

include large sig eq

theorem left_read (o : guardedAt x u = 1) :
    |gapAt x u 22 - floorL z x.input (Angular.Sense.panel z x.input) w| ≤
      fault z x.input (allowance z) := by
  have l := lower_open f large sig a.first.position a.first.gap o
  rw [eq] at l
  exact l

theorem right_read (o : guardedAt x u = 1) :
    |gapAt x u 23 - floorR z x.input (Angular.Sense.panel z x.input) w| ≤
      fault z x.input (allowance z) := by
  have r := lower_open f large sig a.second.position a.second.gap o
  rw [eq] at r
  exact r

theorem guard_read (o : guardedAt x u = 0) :
    |gapAt x u 22 - (floorL z x.input (Angular.Sense.panel z x.input) w -
      kappa (τ z x.input) * (probeAt x u - 830))| ≤ fault z x.input (allowance z) := by
  have m := gap_close f large sig a.first.position a.first.gap
  unfold guardedAt at o
  rw [eq,o,sub_zero,one_mul] at m
  exact m

theorem pair (b : Local.Box x) (o : guardedAt x u = 1) :
    PhysicalLock.Lower (body x) u (gapAt x u 22) ∧
    PhysicalLock.Lower (body x) u (gapAt x u 23) := by
  have k : shifted z x.input (allowance z) .ordinary 0 0 := by simp [shifted]
  have l := shifted_bound f x.input w (a.left_read large sig eq o) k
  rw [show drop 0 0 = 0 by simp [drop],sub_zero] at l
  exact ⟨a.left.lower f large b (Local.a22 x) l,
    a.right.lower f large b (Local.a23 x) (right_bound f x.input w (a.right_read large sig eq o))⟩

theorem closed_at (b : Local.Box x) (o : guardedAt x u = 0)
    {r : stages x.input} {i : Fin (dim x)} (t : Time) (s : time.sweep r i t = u) :
    Angular.Sense.closed f x.input (Angular.Sense.panel z x.input) w (body x) r i := by
  have m := a.guard_read large sig eq o
  have l := closed_bound f x.input w a.bounds.2 m
  have d := a.left.lower f large b (Local.a22 x) l
  refine ⟨gapAt x u 22,probeAt x u,⟨t,by erw [s];exact d⟩,a.bounds.1,m.trans ?_⟩
  have j : travel z x.input ≤ allowance z * (cap x.input * eps (τ z x.input)) :=
    le_mul_of_one_le_left (f.travel_pos x.input).le f.large
  linarith only [j,(f.unit x.input).2.2.1,f.tight x.input,
    show 0 < eps (τ z x.input) from (rates f.pos x.input).positive]

end Work
end
end Bloom.Plan.MeshCert.Accuracy

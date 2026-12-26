import Blooming.AngularSmallSenseQNear
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Logic
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Pattern Angular.Sense.Local Scale
variable {x : Sample} {u : Fin (dim x) → Time} {z : ℚ}
variable {f : Angular.Sense.Fine z (allowance z)} {w : Bits x.input}

namespace ReturnQ
open Trace (Compute)
open PhysicalLock (Frame)
variable {r : stages x.input}

theorem decline_bound {u k r : ℝ} (w : 0 ≤ u) (m : k ≤ 4000) (s : 0 ≤ r) :
    2*u*k/((1+r)*(1+(1-u)^2*r)) ≤ 8000*u := by
  have b : 1 ≤ (1+r)*(1+(1-u)^2*r) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right s)
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) s))
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left m w,mul_le_mul_of_nonneg_left b w]

theorem shift_bound (m : Bench f x) (b : Compute (Angular.Sense.flags x.input r)) :
    |(frame x r).gap time.start -
      floorL z x.input (Angular.Sense.panel z x.input) (Angular.Sense.code x.input r)| ≤
      allowance z * (cap x.input * eps (τ z x.input)) := by
  rw [before]
  have y := (m.work (station_rest b)).left_read m.large m.sig (data_rest _ _) (guard_rest b)
  refine y.trans ?_
  have j : travel z x.input ≤ allowance z * (cap x.input * eps (τ z x.input)) :=
    le_mul_of_one_le_left (f.travel_pos x.input).le f.large
  linarith only [j,(f.unit x.input).2.2.1,f.tight x.input,
    show 0 < eps (τ z x.input) from (rates f.pos x.input).positive]

theorem possible (m : Bench f x) (b : Compute (Angular.Sense.flags x.input r))
    (early : Trend.Early x r (instant f x.input) (allowance z)) :
    PhysicalLock.Lower (body x) (time.sweep r (idxQ x) (instant f x.input))
      ((frame x r).gap (instant f x.input)) := by
  have h : r (idxQ x) = true := b.2.2.2.2.1
  have l := decline_bound (instant f x.input).property.1 early.1.clipped
    (Spatial.nonneg ((body x).hinge (idxQ x)).w)
  have d := (frame x r).loss h (instant f x.input)
  have v := (sides f x.input (Angular.Sense.code x.input r)).1
  have a : - (frame x r).gap (instant f x.input) ≤ sizeError z x.input (allowance z) := by
    unfold sizeError
    change _ ≤ 8000*(allowance z * kappa (τ z x.input)) at l
    linarith only [d,l,abs_le.mp (shift_bound m b),abs_le.mp v,f.unit x.input,f.coarse x.input]
  exact early.2.lower f m.large m.box (Local.a22 x) a

end ReturnQ
end
end Bloom.Plan.MeshCert.Accuracy

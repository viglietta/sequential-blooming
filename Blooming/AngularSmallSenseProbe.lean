import Blooming.AngularSmallSenseFrame
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local
open Reference (truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}

def target (j : Cert.Ref.Axes.Slot) := Panel.eval truth (Cert.Ref.Axes.probes j)
def approx (t : ℚ) (x : Sample) (j : Cert.Ref.Axes.Slot) := ((Angular.Sense.panel t x.input j):ℝ)

namespace Trend
variable (h : Trend ℱ c X truth)
include h

theorem tolerance (j : Cert.Ref.Axes.Slot) :
    Near ℱ (shift X) (fun i => approx (c i) (X i) j)
      (fun _ => target j) (target j) := by
  have m : ∀ i, |approx (c i) (X i) j - target j| ≤ Scale.dyadic (Instrument.digits (c i) (X i).input) :=
    fun i => Reference.triangle_error _ j
  apply Near.aspect
  refine ⟨?_,tendsto_const_nhds,1,zero_le_one,Eventually.of_forall ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.axis_prec
      (fun _ => dist_nonneg) (fun i => by rw [Real.dist_eq]; exact m i)
  intro i
  rw [one_mul]
  exact (m i).trans (h.axis_eps i)

theorem drift {r d : α → ℝ} {j k : Cert.Ref.Axes.Slot}
    (a : Near ℱ (shift X) r (fun _ => target j) (target j))
    (b : Near ℱ (shift X) d (fun _ => target k) (target k)) :
    ∀ᶠ i in ℱ, |r i-approx (c i) (X i) j| + |d i-approx (c i) (X i) k| ≤
      allowance (c i)*Scale.nu (cap (X i).input) (τ (c i) (X i).input)/100 := by
  filter_upwards [aspect_error h (a.trans (h.tolerance j).symm) (by norm_num : (0:ℝ)<200),
    aspect_error h (b.trans (h.tolerance k).symm) (by norm_num : (0:ℝ)<200)] with i p q
  linarith only [p,q]

theorem track {r d : α → ℝ} {j k : Cert.Ref.Axes.Slot} {P : α → V}
    (a : Near ℱ (shift X) r (fun _ => target j) (target j))
    (b : Near ℱ (shift X) d (fun _ => target k) (target k))
    (ar : ∀ i, r i = dot (X i).axes.R (P i))
    (ad : ∀ i, d i = dot (X i).axes.D (P i))
    (l : |target j| < 5000) (u : |target k| < 5000) :
    ∀ᶠ i in ℱ, ∀ f : Angular.Sense.Fine (c i) (allowance (c i)),
      Footprint f (X i).input (X i).axes (P i) (approx (c i) (X i) j) (approx (c i) (X i) k) := by
  filter_upwards [h.drift a b,a.left.abs.eventually (ge_mem_nhds l),
    b.left.abs.eventually (ge_mem_nhds u)] with i m n o f
  constructor
  · rw [←ar];exact n
  · rw [←ad];exact o
  rw [←ar,←ad];exact m
end Trend
end
end Bloom.Plan.MeshCert.Accuracy

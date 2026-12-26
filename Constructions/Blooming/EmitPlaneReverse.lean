import Blooming.EmitPlaneVerticalSite
import Blooming.EmitPlaneVerticalRates
import Blooming.AngularSmallSenseStable

namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Vertical
open Realize (Data)
open Trace (Flag Compute)
open Cert.Ref.Tangent (Y D4)
open Angular.Sense.Local (pos)
open Trend (Viewing carry)
open Spatial.Solid (put)
open Release (normalB)
variable {x : Sample} {s : Fin (dim x) → Time}
set_option maxHeartbeats 600000
open Trend (refAt)
open Cert.Ref.Tangent (tip trim)
variable {z : ℚ}

open Angular.Sense.Local (height shade UpperSite22)
variable {r : stages x.input}

theorem displacement (m : Room x z) (p : 0 < z) (w : Viewing x s) (u : ℝ)
    (v : PhysicalTest.Point) :
    height x v (sweep x s (clock x z u)) 4 - height x v s 4 =
      numerator (dq (first x s 4)) (dq (second x s 4)) (progress x z u) /
        (1+(progress x z u)^2) ∧
    shade x v (sweep x s (clock x z u)) 4 - shade x v s 4 =
      numerator (dg (first x s 4)) (dg (second x s 4)) (progress x z u) /
        (1+(progress x z u)^2) := by
  have a := movement w m.1 (clock x z u) 4
  dsimp only at a
  rw [angle m p] at a
  unfold Local.height shade
  simp only [Trend.same_g v truth,Trend.same_q v truth]
  rw [Trial.sensor,Trial.sensor,←dot_minus,Release.score_sub,dot_swap _ normalB,a]
  simp only [dot_plus,dot_right,numerator,dq,dg]
  constructor <;> ring

theorem reveal (k : Compute (Angular.Sense.flags x.input r)) (t : Time) :
    time.sweep r (x.specimen.index .V) t = sweep x (time.rest r) t := by
  change put (time.rest r) (x.specimen.index .V)
    (if Angular.Sense.flags x.input r .V then time.rev t else t) = _
  rw [(settle _ k).2.2.1]
  rfl

private theorem at_start (x : Sample) (z : ℚ) (r : stages x.input) :
    time.sweep r (x.specimen.index .V) (clock x z 0) = time.rest r := by
  rw [start]
  exact time.initial _ _

theorem outgoing (f : Fine z (allowance z)) (k : Compute (Angular.Sense.flags x.input r))
    (m : Room x z) (b : Rates x z (time.rest r))
    (w : ∀ u, UpperSite22 x (Trial.base z x.input) (sweep x (time.rest r) (clock x z u))) :
    ∃ v : Dock.Outgoing x r (x.specimen.index .V) f, v.scan.w 0 = time.start := by
  let a : Dock.Survey x r (x.specimen.index .V) z :=
    ⟨clock x z,smooth x z,fun u => by rw [reveal k];exact w u⟩
  let d := first x (time.rest r) 4
  let e := second x (time.rest r) 4
  refine ⟨⟨a,Sum.inr ⟨progress x z,dq d,dq e,dg d,dg e,?_,?_,b.speed,b.moderate,
    ?_,b.curvature,?_,?_⟩⟩,start x z⟩
  · rw [progress,phase_val ⟨zero_le_one,le_rfl⟩,one_mul]
  · exact fun u _ => range x f.pos u
  · exact (neg_nonpos.mpr (mul_nonneg (zero_le_one.trans f.large)
      ((f.travel_pos x.input).le.trans (f.travel_nu x.input)))).trans b.velocity
  · intro u _
    change height x (Trial.base z x.input) (time.sweep r (x.specimen.index .V) (clock x z u)) 4 -
      height x (Trial.base z x.input) (time.sweep r (x.specimen.index .V) (clock x z 0)) 4 = _
    rw [at_start,reveal k]
    exact (displacement m f.pos (station_rest k).view u _).1
  intro u _
  change shade x (Trial.base z x.input) (time.sweep r (x.specimen.index .V) (clock x z u)) 4 -
    shade x (Trial.base z x.input) (time.sweep r (x.specimen.index .V) (clock x z 0)) 4 = _
  rw [at_start,reveal k]
  exact (displacement m f.pos (station_rest k).view u _).2

end Vertical

theorem Trend.reverseV (g : Trend ℱ c X truth) :
    ∀ᶠ i in ℱ, ∀ f : Fine (c i) (allowance (c i)), ∀ r : stages (X i).input,
      Trace.Compute (Angular.Sense.flags (X i).input r) →
      ∃ m : Dock.Outgoing (X i) r ((X i).specimen.index .V) f, m.scan.w 0 = time.start := by
  let β := fun i => {r : stages (X i).input // Trace.Compute (Angular.Sense.flags (X i).input r)}
  let p : ∀ i, β i := fun i => ⟨_,idle_compute _⟩
  have all : ∀ᶠ i in ℱ, ∀ r : β i, ∀ f : Fine (c i) (allowance (c i)),
      ∃ m : Dock.Outgoing (X i) r.val ((X i).specimen.index .V) f, m.scan.w 0 = time.start := by
    apply Contact.throughout p
    intro r
    let s := fun i => time.rest (r i).val
    have w : ∀ i, Station (X i) (s i) := fun i => station_rest (r i).property
    filter_upwards [Vertical.room g,Vertical.rates g s,Vertical.sites g w] with i h b q f
    exact Vertical.outgoing f (r i).property h b q
  exact all.mono fun _ u f r k => u ⟨r,k⟩ f
end
end Bloom.Plan.MeshCert.Accuracy

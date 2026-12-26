import Blooming.EmitPlaneVerticalLimit
import Blooming.PanelSwivelObserve
import Blooming.EmitPlaneMargins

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

def progress (x : Sample) (z : ℚ) (u : ℝ) :=
  (phase u).val * (Angular.Sense.mark z x.input / 100)

def clock (x : Sample) (z : ℚ) (u : ℝ) :=
  Swivel.dial 0 (length x) (progress x z u)

theorem range (x : Sample) (p : 0 < z) (u : ℝ) :
    0 ≤ progress x z u ∧ progress x z u ≤ travel z x.input := by
  obtain ⟨h,m,b⟩ := Release.budget p x.input
  have w : 0 ≤ Angular.Sense.mark z x.input / 100 := by linarith only [h,m]
  exact ⟨mul_nonneg (phase u).property.1 w,
    (mul_le_of_le_one_left w (phase u).property.2).trans (by linarith only [h,m,b])⟩

theorem start (x : Sample) (z : ℚ) : clock x z 0 = time.start := by
  have e : progress x z 0 = 0 := by rw [progress,phase_start];exact zero_mul _
  rw [clock,e,Swivel.dial,Swivel.zero,zero_div,phase_start]

theorem smooth (x : Sample) (z : ℚ) : Continuous (fun u => (clock x z u).val) :=
  Swivel.dial_cont _ _ (phase_cont.mul continuous_const) (by simp)

def Room (x : Sample) (z : ℚ) := 0 < Spatial.sq (spin x .V) ∧ travel z x.input ≤ length x

theorem angle (m : Room x z) (p : 0 < z) (u : ℝ) :
    (clock x z u).val * length x = progress x z u := by
  have h := range x p u
  have e : 0 ≤ Swivel.advance 0 (progress x z u) ∧
      Swivel.advance 0 (progress x z u) ≤ length x := by
    rw [Swivel.zero]
    exact ⟨h.1,h.2.trans m.2⟩
  exact (Swivel.dial_val (mag_pos m.1) e).trans (Swivel.zero _)

theorem room (g : Trend ℱ c X truth) : ∀ᶠ i in ℱ, Room (X i) (c i) := by
  have l := length_limit g
  have e := g.shift_zero.eventually (ge_mem_nhds (half_pos positive))
  filter_upwards [g.fine,e,l.eventually (le_mem_nhds (half_lt_self positive))] with i f u a
  constructor
  · have p : 0 < length (X i) := (half_pos positive).trans_le a
    exact Real.sqrt_pos.mp p
  refine (f.travel_nu _).trans (le_trans ?_ (u.trans a))
  unfold shift
  rw [g.generated_scale]

private theorem one_coord {f g r d : α → ℝ} {u : ℝ}
    (h : Near ℱ r f g u) (e : f =ᶠ[ℱ] d) : Near ℱ r d g u := by
  obtain ⟨a,b,k⟩ := h.bound
  exact ⟨h.left.congr' e,h.right,a,b,(k.and e).mono fun i m => by rw [←m.2];exact m.1⟩

theorem change_left {f h d : α → V} {r : α → ℝ} {p : V}
    (u : Close ℱ r f h p) (e : f =ᶠ[ℱ] d) : Close ℱ r d h p :=
  ⟨one_coord u.x (e.mono fun _ j => congrArg Prod.fst j),
   one_coord u.y (e.mono fun _ j => congrArg (fun p : V => p.2.1) j),
   one_coord u.z (e.mono fun _ j => congrArg (fun p : V => p.2.2) j)⟩
end Vertical
end
end Bloom.Plan.MeshCert.Accuracy

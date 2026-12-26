import Blooming.EmitPlaneVerticalSign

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

open Realize (tend_dot)

def dq (p : V) := 2 * dot (pt truth Y) p
def dg (p : V) := 2 * dot normalB p

structure Rates (x : Sample) (z : ℚ) (s : Fin (dim x) → Time) : Prop where
  speed : 79+1 ≤ dq (first x s 4)
  moderate : -allowance z ≤ dq (second x s 4)
  velocity : 0 ≤ dg (first x s 4)
  curvature : -allowance z ≤ dg (second x s 4)

variable (g : Trend ℱ c X truth)
include g
private theorem bounded {f : α → ℝ} {a : ℝ} (h : Tendsto f ℱ (𝓝 a)) :
    ∀ᶠ i in ℱ, -allowance (c i) ≤ f i := by
  filter_upwards [g.allow.eventually (eventually_ge_atTop (1-a)),
    h.eventually (le_mem_nhds (sub_one_lt a))] with i e l
  linarith only [e,l]

theorem rates (s : ∀ i, Fin (dim (X i)) → Time) :
    ∀ᶠ i in ℱ, Rates (X i) (c i) (s i) := by
  obtain ⟨a,b⟩ := coefficients g s g.side4.left
  have f := (tend_dot (tendsto_const_nhds (x:=pt truth Y)) a).const_mul 2
  have m := (tend_dot (tendsto_const_nhds (x:=pt truth Y)) b).const_mul 2
  have v := (tend_dot (tendsto_const_nhds (x:=normalB)) a).const_mul 2
  have t := (tend_dot (tendsto_const_nhds (x:=normalB)) b).const_mul 2
  have h : 79+1 < dq (firstRef (pt truth D4)) := by unfold dq;linarith only [fast]
  have j : 0 < dg (firstRef (pt truth D4)) := mul_pos (by norm_num) upward
  filter_upwards [f.eventually (le_mem_nhds h),bounded g m,
    v.eventually (le_mem_nhds j),bounded g t] with i p q r d
  exact ⟨p,q,r,d⟩
end Vertical
end
end Bloom.Plan.MeshCert.Accuracy

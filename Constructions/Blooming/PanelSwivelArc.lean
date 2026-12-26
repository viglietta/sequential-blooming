import Blooming.PanelSwivelTail
namespace Bloom.Plan.MeshCert.Accuracy.Swivel
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample}
open Target Pattern
open Cert.Ref.Panel (pt U)
open Reference (truth)
open Trace (Flag)
open Finish.Chain
open Angular.Sense.Local (dim)
variable {x : Sample}

open Dock (prefixQ center Aligned Offset)
open Release (twist)
open Scale (nu)
open Set
variable {z : ℚ} {K : ℝ} {r : stages x.input} {i : Fin (dim x)}

open Angular.Sense.Local (viewed UpperSite22 Scan22)
open Cert.Ref.Tangent (Y tip)
open Release (normalB)
open Trend (refAt)
open Realize (tend_dot)
variable {s : ∀ i, Fin (dim (X i)) → Time} {y : α → V}
variable (g : Trend ℱ c X truth)

def da (p : V) := 2 * dot (cross pole p) (pt truth Y)
def db (p : V) := 2 * dot (cross pole (cross pole p)) (pt truth Y)
def dj (p : V) := 2 * dot (cross pole p) normalB
def dk (p : V) := 2 * dot (cross pole (cross pole p)) normalB

structure GoodArc (z : ℚ) (x : Sample) (p : V) : Prop where
  fast : 851 ≤ da p
  slow : da p ≤ 2000
  moderate : |db p| ≤ allowance z
  rate : |dj p| ≤ allowance z * nu (cap x.input) (τ z x.input)
  curvature : |dk p| ≤ allowance z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ceiling : da (pt truth tip) < 2000 := by
  have b := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=1000-Cert.V.dot (Cert.V.cross Cert.Ref.F tip) Y) (by decide +kernel)
  change 0 < ((1000:ℤ):ℝ) - dot (cross pole (pt truth tip)) (pt truth Y) at b
  rw [Int.cast_ofNat] at b
  unfold da
  linarith only [b]

include g
theorem contained {a : α → ℝ} {u : ℝ} (h : Tendsto a ℱ (𝓝 u)) :
    ∀ᶠ i in ℱ, |a i| ≤ allowance (c i) := by
  filter_upwards [h.abs.eventually (ge_mem_nhds (lt_add_one |u|)),
    g.allow.eventually (eventually_ge_atTop (|u|+1))] with i l r
  exact l.trans r

theorem arc_bounds {f : α → V}
    (h : Close ℱ (shift X) f (fun _ => pt truth tip) (pt truth tip)) :
    ∀ᶠ i in ℱ, GoodArc (c i) (X i) (f i) := by
  have m := Close.const ℱ (shift X) pole
  have n := Close.const ℱ (shift X) (pt truth Y)
  have l := Close.const ℱ (shift X) normalB
  have t := Near.const ℱ (shift X) 2
  have a := m.cross h
  have b := m.cross a
  have f₁ := (t.mul (a.dot n)).left
  have k := aspect_error g (a.dot l) (a:=2) (by norm_num)
  filter_upwards [f₁.eventually (le_mem_nhds (show 851 < da (pt truth tip) by
      unfold da; linarith only [Release.rapid])),f₁.eventually (ge_mem_nhds ceiling),
    contained g (t.mul (b.dot n)).left,k,contained g (t.mul (b.dot l)).left] with i p q r j u
  refine ⟨p,q,r,?_,u⟩
  rw [Release.stationary,sub_zero] at j
  rw [dj,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [j]

theorem reference4 (h : Trend.Placed ℱ c X s) :
    Close ℱ (shift X) (fun i => viewed (X i) (s i) 4) (fun _ => pt truth tip) (pt truth tip) := by
  have t := g.travel_point h (k:=4) g.side4
  rw [Secant.at_four g.box] at t
  exact t

theorem reference22 (h : Trend.Placed ℱ c X s) :
    Close ℱ (shift X) (fun i => viewed (X i) (s i) 22)
      (fun _ => pt truth Secant.end22) (pt truth Secant.end22) := by
  have t := g.travel_point h (k:=22) g.side22
  rw [Secant.stage_end22] at t
  exact t

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

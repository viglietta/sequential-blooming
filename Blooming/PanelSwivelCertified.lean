import Blooming.PanelSwivelObserve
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

set_option genInjectivity false
set_option genSizeOfSpec false
structure Query (x : Sample) (z : ℚ) (K : ℝ) where
  a : Fin (dim x) → Time
  b : Fin (dim x) → Time
  y : V
  d : ℝ
  near : Dock.Nearby x z K a
  close : mag y ≤ budget z K x
  small : |d| ≤ |travel z x.input|
  move : ∀ k, viewed x b k = Release.twist y d (viewed x a k)

def Certified (x : Sample) (z : ℚ) (K : ℝ) : Prop :=
  ∀ q : Query x z K, GoodArc z x (viewed x q.a 4 - q.y) ∧
    (q.b (Contact.high x) = time.finish → UpperSite22 x (Trial.base z x.input) q.b)

def still (x : Sample) (z : ℚ) (h : 0 ≤ K) : Query x z K where
  a := time.rest (idle x.input)
  b := time.rest (idle x.input)
  y := 0
  d := 0
  near := (Dock.observed _ _ _ (station_rest (idle_compute _)) h).nearby
  close := by rw [Realize.mag_zero,budget];positivity
  small := by rw [abs_zero]; exact abs_nonneg _
  move := by intro k; simp [Release.twist]

include g
theorem certified (h : 0 ≤ K) : ∀ᶠ i in ℱ, Certified (X i) (c i) K := by
  unfold Certified
  apply Contact.throughout (fun i => still (X i) (c i) h)
  intro q
  have z := pivot_shift g h (fun i => (q i).close)
  have w : Trend.Placed ℱ c X (fun i => (q i).a) := g.displaced h (fun i => (q i).near)
  have d := angle_small g (fun i => (q i).small)
  have p := reference4 g w
  have t := reference22 g w
  have a := arc_bounds g ((p.sub z).change (fun _ => rfl)
    (fun _ => sub_zero _) (sub_zero _))
  have b := sites (s:=fun i => (q i).b)
    ((close_twist z d p).change (fun i => ((q i).move 4).symm) (fun _ => rfl) rfl)
    ((close_twist z d t).change (fun i => ((q i).move 22).symm) (fun _ => rfl) rfl) c
  exact a.and b

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

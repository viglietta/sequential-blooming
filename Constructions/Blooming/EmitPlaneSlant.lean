import Blooming.EmitPlaneMetric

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
namespace Secant
open Contact (edgeScore stopFoot)
variable (x : Sample) (u : Fin (dim x) → Time) (p : PhysicalTest.Point)

def offset := Trial.sensor p (viewed x u 22) - Trial.sensor p (viewed x u 4)
def slope := -(Trial.edge p (viewed x u 22) - Trial.edge p (viewed x u 4)) / offset x u p

theorem coincide (h : offset x u p ≠ 0) :
    edgeScore p (slope x u p) (stopFoot x u 22) =
      edgeScore p (slope x u p) (stopFoot x u 4) := by
  change Trial.edge p (viewed x u 22) + slope x u p * Trial.sensor p (viewed x u 22) =
    Trial.edge p (viewed x u 4) + slope x u p * Trial.sensor p (viewed x u 4)
  have a : slope x u p * offset x u p =
      -(Trial.edge p (viewed x u 22) - Trial.edge p (viewed x u 4)) :=
    div_mul_cancel₀ _ h
  rw [offset,mul_sub] at a
  linarith only [a]

end Secant

namespace Trend
variable (g : Trend ℱ c X truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}
include g

theorem slant (w : ∀ i, Viewing (X i) (s i)) :
    ∀ᶠ i in ℱ, ∀ f : Fine (c i) (allowance (c i)), Pass.Slant (X i) f (s i) := by
  have u := g.travel_tip w (k:=22) g.side22
  have v := g.travel_tip w (k:=4) g.side4
  have a := (u.edge (refAt c X)).sub (v.edge (refAt c X))
  have b := (u.sensor (refAt c X)).sub (v.sensor (refAt c X))
  have h := a.neg.div b Secant.secant_nonzero
  have e := g.slope_accuracy (D:=fun i => Secant.slope (X i) (s i) (refAt c X i))
    (h.change (fun _ => rfl) (fun _ => Secant.exact_slope) Secant.exact_slope)
  filter_upwards [e,b.left.eventually (isOpen_ne.mem_nhds Secant.secant_nonzero)] with i k t f
  refine ⟨_,k f,?_⟩
  rw [Secant.coincide (X i) (s i) (refAt c X i) t]
  exact id

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

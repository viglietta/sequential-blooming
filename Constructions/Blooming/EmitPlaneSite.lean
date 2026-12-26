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
open Cert.Ref.Tangent (Y L m baseB tip trim D4)
namespace Secant
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
theorem tip_height :
    1200 < 4230 - (pt truth tip).2.2 ∧ 4230 - (pt truth tip).2.2 < 2000 := by
  have a := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=3030-tip.z) (by decide +kernel)
  have b := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=tip.z-2230) (by decide +kernel)
  change 0 < ((3030:ℤ):ℝ) - (pt truth tip).2.2 at a
  change 0 < (pt truth tip).2.2 - ((2230:ℤ):ℝ) at b
  rw [Int.cast_ofNat] at a b
  constructor <;> linarith only [a,b]

theorem cap_height :
    |4230 - (pt truth Secant.end22).2.2| < 100000 := by
  have a := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=104230-Secant.end22.z) (by decide +kernel)
  have b := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=Secant.end22.z+95770) (by decide +kernel)
  change 0 < ((104230:ℤ):ℝ) - (pt truth Secant.end22).2.2 at a
  change 0 < (pt truth Secant.end22).2.2 + ((95770:ℤ):ℝ) at b
  rw [Int.cast_ofNat] at a b
  rw [abs_lt]
  constructor <;> linarith only [a,b]

theorem cap_shade :
    |Trial.edge truth (pt truth Secant.end22)| < 100000 := by
  let z := Cert.V.dot L Secant.end22 - m*Cert.V.dot Cert.Ref.F Secant.end22 -
    (Cert.V.dot L baseB - m*Cert.V.dot Cert.Ref.F baseB)
  have a := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=100000-z) (by decide +kernel)
  have b := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=z+100000) (by decide +kernel)
  change 0 < ((100000:ℤ):ℝ) - Trial.edge truth (pt truth Secant.end22) at a
  change 0 < Trial.edge truth (pt truth Secant.end22) + ((100000:ℤ):ℝ) at b
  rw [Int.cast_ofNat] at a b
  rw [abs_lt]
  constructor <;> linarith only [a,b]

end Secant

namespace Trend
variable (g : Trend ℱ c X truth)
variable {s : ∀ i, Fin (dim (X i)) → Time}
include g

set_option maxHeartbeats 750000 in
theorem upper_site22 (w : Placed ℱ c X s) :
    ∀ᶠ i in ℱ, s i (Contact.high (X i)) = time.finish →
      Local.UpperSite22 (X i) (refAt c X i) (s i) := by
  have d := g.travel_point w (k:=4) g.side4
  have e := g.travel_point w (k:=22) g.side22
  have u := (e.sensor (refAt c X)).left.eventually (le_mem_nhds Secant.sensor_22)
  have y := ((Near.const ℱ (shift X) 4230).sub d.z).left
  have v := (d.edge (refAt c X)).left.abs
  have b := ((Near.const ℱ (shift X) 4230).sub e.z).left.abs
  have t := (e.edge (refAt c X)).left.abs
  have q : Trial.edge truth (pt truth tip) = 0 := Reference.at_root.2.2.1
  rw [Secant.at_four g.box] at y v
  rw [Secant.stage_end22] at b t
  rw [q,abs_zero] at v
  filter_upwards [u,y.eventually (le_mem_nhds Secant.tip_height.1),
    y.eventually (ge_mem_nhds Secant.tip_height.2),v.eventually (ge_mem_nhds zero_lt_one),
    b.eventually (ge_mem_nhds Secant.cap_height),t.eventually (ge_mem_nhds Secant.cap_shade)]
      with i hu hy hz hv hb ht op
  exact ⟨op,hu,⟨hy,hz⟩,hv,hb,ht⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

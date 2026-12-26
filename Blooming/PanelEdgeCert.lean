import Blooming.PanelScore

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Spatial.Panel.Strip Pattern
open Angular.Fan (Axes)
open Trace (Flag)
open Filter Topology
open Realize (members)
open Cert.Ref (bounds)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point} {X : α → Sample}
open Cert.Ref
open Compact.Emit (register)

namespace Contact
variable {x : Sample} {s : Fin (x.specimen.n+16) → Time}
open Realize.Skyline (TestPath)
open Cert.Ref.Panel (delta eval)

def reading (c : Cert.Ref.X) (p : Pt) : Cert.Ref.X :=
    Cert.V.dot Tangent.L (p-O) - Tangent.m * Cert.V.dot Cert.Ref.F (p-O) -
      (Cert.V.dot Tangent.L Tangent.baseB - Tangent.m * Cert.V.dot Cert.Ref.F Tangent.baseB) +
      c * Cert.V.dot Tangent.Y (p-O)
def certify (a : Pt → Pt) : Bool :=
  [47/10,48/10].all fun c =>
    let ok := fun p => Cert.Expr.positive bounds (-reading c (a p)-2)
    [6,28,29].all (fun i => ok (Realize.corner i)) &&
    [788,831].all fun r => [0,8].all fun d => [-(9/4096),0].all fun h => ok (O+mark r d h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem send_score : certify (Realize.Skyline.step false) = true := by decide +kernel

theorem upper_bound {p : Pt} {c : Cert.Ref.X} (box : Cert.Brackets bounds v)
    (u : Cert.Expr.positive bounds (-reading c p-2) = true) :
    edgeScore v (eval v c) (delta v p) < -2 := by
  have t := Cert.Expr.pos Cert.realRoot box u
  change 0 < -edgeScore v (eval v c) (delta v p) - ((2:ℤ):ℝ) at t
  rw [Int.cast_ofNat] at t
  linarith only [t]

theorem coefficients (u v : PhysicalTest.Point) (c : ℝ) (p : V) :
    edgeScore u c p = edgeScore v c p := by
  unfold edgeScore PanelB.g PanelB.q
  simp only [PanelB.normal,PanelB.direction,PanelB.base,PanelB.slope,PanelB.Y]

def Below (x : Sample) (c : ℝ) (v : PhysicalTest.Point) (p : V) :=
  ∀ s, Realize.Shows x.specimen (Realize.Skyline.z false) s →
    edgeScore v c (Spatial.Panel.place x.specimen.body s (number W) p) ≤ -1

theorem lower_edge (a : TestPath false) (g : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {p : Pt} {c : Cert.Ref.X} {f : α → V} (h : Tendsto f ℱ (𝓝 (delta v p)))
    (r : Cert.Expr.positive bounds (-reading c (a.send p)-2) = true) :
    ∀ᶠ i in ℱ, Below (X i) (eval v c) v (f i) := by
  have m := g.flight box
  have e := a.follows m box h
  obtain ⟨w,b,l⟩ := along_score v (eval v c)
  have u := upper_bound (p:=a.send p) (c:=c) box r
  rw [l] at u
  have e₁ := (Realize.tend_dot (tendsto_const_nhds (x:=w)) e).add_const b
  have d : Tendsto (fun i => mag (f i)) ℱ (𝓝 (mag (delta v p))) := (Realize.tend_dot h h).sqrt
  have y := e₁.add ((m.tail.mul (d.const_add 1)).const_mul (mag w))
  rw [zero_mul,mul_zero,add_zero] at y
  filter_upwards [y.eventually (ge_mem_nhds (u.trans (by norm_num : (-2:ℝ) < -1)))] with i q s k
  rw [l]
  have z := (X i).specimen.drift (f:=number W) (.inr rfl) k w (f i)
  apply (add_le_add z (le_refl b)).trans
  rw [add_right_comm]
  exact q

end Contact

end
end Bloom.Plan.MeshCert

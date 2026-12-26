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
open Cert.Ref.Panel (pt U)
open Realize.Skyline (land z)
def risePt : Pt := O + Cert.Ref.unit (plane .c).N
def shade (a : Pt → Pt) (k : Nat) :=
  Cert.V.dot (a risePt - a O) (land (some .a) k - a O)

def remains : List Nat := [0,1,3,4,21]
theorem edges : ∀ k ∈ rim (some .a), k = 22 ∨ k = 23 ∨ k ∈ remains := by decide +kernel

def tested (a : Pt → Pt) : Bool :=
  remains.all (fun k => Cert.Expr.positive bounds (-shade a k - 1))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fixed_test : tested (Realize.Skyline.step false) = true := by decide +kernel

theorem shade_value (a : TestPath false) (box : Cert.Brackets bounds v) (k : Nat)
    (e : k ∈ remains) :
    dot (delta v (a.send risePt) - delta v (a.send O))
      (delta v (land (some .a) k) - delta v (a.send O)) < -1 := by
  have c : tested a.send = true := by rw [a.rule]; exact fixed_test
  have t := Cert.Expr.pos Cert.realRoot box (List.all_eq_true.mp c k e)
  change 0 < -dot (pt v (a.send risePt) - pt v (a.send O))
      (pt v (land (some .a) k) - pt v (a.send O)) - ((1:ℤ):ℝ) at t
  simp only [delta,sub_sub_sub_cancel_right]
  rw [Int.cast_one] at t
  linarith only [t]

end Contact

end
end Bloom.Plan.MeshCert

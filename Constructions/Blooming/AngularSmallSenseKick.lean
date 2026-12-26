import Blooming.AngularSmallSenseMotions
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

namespace ReturnQ
open Cert.Ref.Tangent (trim D4 edge)
def w := Cert.V.scale (stop*Kc) edge
def p := Cert.Ref.axis Cert.Ref.F (-Cert.Ref.y) (trim D4)
def n := unit (plane .c).N
def l := Cert.V.dot n (Cert.V.cross w p)
def j := -Cert.V.dot n (Cert.V.cross w (Cert.V.cross w p))
def r := Cert.V.dot w w
def kick := (1-r)*l + 2*j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem certificate : Local.fits 0 4000 kick = true := by decide +kernel

theorem speed :
    0 < PhysicalLock.Frame.kick (Panel.eval truth l) (Panel.eval truth j) (Panel.eval truth r) 0 ∧
    PhysicalLock.Frame.kick (Panel.eval truth l) (Panel.eval truth j) (Panel.eval truth r) 0 < 4000 := by
  have h := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=kick-Cert.Expr.integer 0) (Bool.and_eq_true_iff.mp certificate).1
  have m := Cert.Expr.pos Cert.realRoot Reference.at_root.1
    (e:=Cert.Expr.integer 4000-kick) (Bool.and_eq_true_iff.mp certificate).2
  change 0 < (((1:ℤ):ℝ) - Panel.eval truth r)*Panel.eval truth l + ((2:ℤ):ℝ)*Panel.eval truth j -
    ((0:ℤ):ℝ) at h
  change 0 < ((4000:ℤ):ℝ) - ((((1:ℤ):ℝ) - Panel.eval truth r)*Panel.eval truth l +
    ((2:ℤ):ℝ)*Panel.eval truth j) at m
  norm_num only [Int.cast_ofNat,Int.cast_one,Int.cast_zero,sub_zero,sub_pos] at h m
  simp only [PhysicalLock.Frame.kick,zero_mul,add_zero,sub_zero]
  exact ⟨h,m⟩

end ReturnQ
end
end Bloom.Plan.MeshCert.Accuracy

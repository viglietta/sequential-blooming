import Blooming.PanelSigned
import Blooming.PanelShade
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
open Realize (chain_motion dist_le_mag child_one tend_dir unit_dir)

theorem normalW (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    Tendsto (fun i => (X i).specimen.body.plane (number W)) ℱ (𝓝 (delta v risePt)) := by
  have nz : U v .c ≠ 0 := by
    intro e
    have g := child_one box
    simp [e,Spatial.sq,dot] at g
  have c := tend_dir h.guardN nz
  have t : delta v risePt = U v .c := by
    rw [delta,risePt,Cert.Ref.Panel.add_pt,add_sub_cancel_left];rfl
  rw [unit_dir (child_one box)] at c
  rw [t]
  apply c.congr' (Eventually.of_forall fun i => ?_)
  change _ = (X i).valid.signs.body.plane (number W)
  rw [(X i).valid.signs.plane_eq]; rfl

theorem levelW (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    Tendsto (fun i => (X i).specimen.body.offset (number W)) ℱ (𝓝 0) := by
  have m : Tendsto (fun i => mag (Target.real (X i).seed.guard.1)) ℱ (𝓝 (1 : ℝ)) := by
    have t := (Realize.tend_dot h.guardN h.guardN).sqrt
    rw [show dot (U v .c) (U v .c) = 1 from child_one box,Real.sqrt_one] at t
    exact t
  have c := ((tendsto_const_nhds (x:=(1:ℝ))).div m one_ne_zero).mul h.guardD
  rw [mul_zero] at c
  apply c.congr' (Eventually.of_forall fun i => ?_)
  change _ = (X i).valid.signs.body.offset (number W)
  rw [(X i).valid.signs.offset_eq];rfl

def atW (x : Sample) (s : Fin (x.specimen.n+16) → Time) (p : V) :=
  x.specimen.follow (z false) (fixedRoute .Q)
    (x.specimen.body.action.place s x.specimen.tail p)

theorem sameW (h : Realize.Shows x.specimen (z false) s) (p : V) :
    x.specimen.body.world s (number W) p = atW x s p := by
  change x.specimen.body.world s (x.specimen.face .guard) p = _
  rw [Solid.world,x.specimen.guard_path,Action.append]
  exact x.specimen.on_route s _ h .Q (by decide) _

theorem swing (a : TestPath false) (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (u : ∀ i, Fin ((X i).specimen.n+16) → Time) {P : α → V} {p : Pt}
    (r : Tendsto P ℱ (𝓝 (delta v p))) :
    Tendsto (fun i => atW (X i) (u i) (P i)) ℱ (𝓝 (delta v (a.send p))) := by
  have f := h.flight box
  apply a.follows f box
  have m : Tendsto (fun i => mag (P i)) ℱ (𝓝 (mag (delta v p))) :=
    (Realize.tend_dot r r).sqrt
  have e := f.tail.mul (m.const_add 1)
  rw [zero_mul] at e
  have t : Tendsto (fun i => (X i).specimen.body.action.place (u i) (X i).specimen.tail (P i) - P i)
      ℱ (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e (fun _ => dist_nonneg) ?_
    intro i
    apply (dist_le_mag ..).trans
    rw [sub_zero]
    exact chain_motion ..
  simpa using t.add r

end Contact

end
end Bloom.Plan.MeshCert

import Blooming.PanelLow
import Blooming.PanelFence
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

def Four (x : Sample) (s : Fin (x.specimen.n+16) → Time) :=
  signedA x s 22 < 0 ∧ signedA x s 23 < 0 ∧
  ∃ v : PhysicalTest.Point, ∃ C : ℝ, 47/10 ≤ C ∧ C ≤ 48/10 ∧
    edgeScore v C (stopFoot x s 4) < 0 ∧ edgeScore v C (stopFoot x s 22) < 0

theorem check_four (l : FreeLow x) (b : FreeHigh x) (w : Realize.Shows x.specimen (z false) s)
    (op : s (high x) = Spatial.time.finish) (h : Four x s) : Tips x.specimen.body s := by
  obtain ⟨p,q,v,C,m,n,r,t⟩ := h
  intro f g i j
  rcases j with u|u
  · exact low_safe (both_low l w p q) f g i u
  exact high_safe (b v s w C m n r t) op f g i u

def Reduced (x : Sample) := ∀ s, (∀ j, s (flag (register x.input) j) =
    if Route.work j then Spatial.time.finish else Spatial.time.start) →
    Four x s → Far x.specimen.body s

theorem reduce (p : PairTest x) (l : FreeLow x) (b : FreeHigh x) : Reduced x := by
  intro t e h
  apply p t e
  apply check_four l b _ (e .B) h
  intro j
  exact (congrArg Subtype.val (e j)).trans (by simp only [z,Bool.false_eq_true,ite_false];split <;> rfl)

end Contact

end
end Bloom.Plan.MeshCert
namespace Bloom.Plan.EmitPlane.Instrument.Forge
open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref (bounds)
open Spatial
open MeshCert (Sample)
open Filter Topology
noncomputable section
variable {c : ℚ} {v : Fixed}
theorem four : Uniform MeshCert.Contact.Reduced := by
  obtain ⟨d,p,e,w⟩ := pair_test
  obtain ⟨b,q,k,s⟩ := lift_samples
    (fun x => MeshCert.Contact.FreeLow x ∧ MeshCert.Contact.FreeHigh x)
    (fun _ _ a h => (MeshCert.Contact.low_enough h a).and (MeshCert.Contact.high_enough h a))
  refine ⟨min d b,lt_min p q,(min_le_left _ _).trans e,fun c u r x h => ?_⟩
  obtain ⟨m,n⟩ := s c u (r.trans (min_le_right ..)) x h
  exact MeshCert.Contact.reduce (w c u (r.trans (min_le_left ..)) x h) m n

end
end Bloom.Plan.EmitPlane.Instrument.Forge

import Blooming.PanelFlights

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Spatial.Panel.Strip Pattern
open Angular.Fan (Axes)
open Trace (Flag)
open Filter Topology
open Realize (members)
open Cert.Ref (bounds)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point} {X : α → Sample}
open Realize.Skyline
open Compact.Emit (register)

def Tips {n : Nat} (d : Solid (n+16)) (s : Fin (n+16) → Time) :=
  ∀ p q : d.Point, p.face = number W →
    (q.face = number (Pattern.label .a) ∨ q.face = number (Pattern.label .B)) →
    ¬ d.motion.Touch s p q

def PairTest (x : Sample) :=
  ∀ s, (∀ j, s (flag (register x.input) j) =
    if Route.work j then Spatial.time.finish else Spatial.time.start) →
    Tips x.specimen.body s → Far x.specimen.body s

theorem Past.Limits.at_work (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, SixSmall (X i).specimen.table → (∃ a : Panel.Strip (X i).specimen.body, a.OpenSide) →
      PairTest (X i) := by
  have a : ∀ᶠ i in ℱ, ∀ j ∈ beyond, SixSmall (X i).specimen.table → ∀ s,
      Realize.Shows (X i).specimen (z false) s → OutsideCheck false j (X i).specimen.table s (j.map Sum.inl) :=
    members beyond _ (fun _ g => h.opposed box g)
  filter_upwards [a] with i u sm b s e checks
  obtain ⟨_,w⟩ := b
  have r : Realize.Shows (X i).specimen (z false) s := by
    intro j
    exact (congrArg Subtype.val (e j)).trans (by simp only [z,Bool.false_eq_true,ite_false];split <;> rfl)
  apply w.rest (e .Q) (e .T)
  intro p q m off ext n
  obtain ⟨j,g,k⟩ := outside_kind ext n
  by_contra hit
  apply (u j g sm s r).miss p q m off k _ hit
  intro close same
  apply checks p q same _ hit
  rw [← k]
  simp [closeBy] at close
  rcases close with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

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

theorem pair_test : Uniform MeshCert.PairTest := by
  obtain ⟨b,p,q,t⟩ := lift_samples
    (fun x => Panel.Strip.SixSmall x.specimen.table →
      (∃ a : Panel.Strip x.specimen.body, a.OpenSide) → MeshCert.PairTest x)
    (fun _ _ a h => h.at_work a)
  refine ⟨b,p,q,fun c pc lc x e => ?_⟩
  have u := launch pc (lc.trans (q.trans limit_le)) x e
  exact t c pc lc x e u.1 u.2.1

end
end Bloom.Plan.EmitPlane.Instrument.Forge

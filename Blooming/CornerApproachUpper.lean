import Blooming.CornerApproachWeights
import Blooming.PanelMotion

namespace Bloom.Plan.MeshCert.Accuracy.Motion
open Filter Spatial
open EmitPlane.Reference (truth)
open Angular.Sense.Local (dim)
open Pattern (number W)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {s : ∀ i, Fin (dim (X i)) → Time}

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
attribute [local irreducible] Contact.edgeScore truth

theorem upper (g : Trend ℱ c X truth) (w : ∀ i, Working (X i) (s i)) :
    ∀ᶠ i in ℱ, Contact.Four (X i) (s i) →
      ∃ v C, ∀ t : Time, Contact.highOK (X i) (run (X i) (s i) t) v C := by
  filter_upwards [Contact.high_enough g.past g.box,Finish.Transit.GateC.support g.past g.box]
    with i h b f
  obtain ⟨_,_,v,C,l,r,a,d⟩ := f
  rw [Contact.coefficients v truth] at a d
  have ready := h truth (s i) (Release.shows (w i)) C l r a d
  refine ⟨truth,C,fun t k hk q => ?_⟩
  let x := X i
  let y : x.specimen.body.Point :=
    ⟨number W,x.specimen.table.atPoint k,(x.specimen.table.meets hk _).mpr q⟩
  have u : Finish.Transit.Fixed x Route.work (s i) := w i
  have p : Contact.edgeScore truth C (x.specimen.body.motion.place (s i) y) < 0 :=
    ready k hk q
  exact b (s i) u C l r y rfl p t

end
end Bloom.Plan.MeshCert.Accuracy.Motion

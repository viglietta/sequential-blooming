import Blooming.PanelSwivelProbe
import Blooming.PanelSwivelSweep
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

open Trace (Opens)
abbrev flagsAt (x : Sample) (r : stages x.input) := Angular.Sense.flags x.input r

theorem enter (u : Control x z K) (e : Certified x z (16*K)) (f : Fine z (allowance z))
    (m : Dock.Launch x r i) : Nonempty (Dock.Incoming x r i f (16*K)) := by
  obtain ⟨j,y,w⟩ := channel u m
  have b : (fun t => instant x r j (prior z x t)) 1 = instant x r j 0 := by simp [prior,phase]
  exact ⟨(w.enter u m).enter f e b (w.matching u m)⟩

theorem over (u : Control x z K) (e : Certified x z (16*K)) (f : Fine z (allowance z))
    (m : Dock.Launch x r i)
    (h : Opens (flagsAt x r) (flagsAt x (Bloom.toggle r i)) .P ∨
      (Opens (flagsAt x r) (flagsAt x (Bloom.toggle r i)) .C ∧ flagsAt x r .R = true)) :
    ∃ p : Dock.Outgoing x r i f, Aligned x r i z (16*K) (p.scan.w 0) := by
  obtain ⟨j,y,w⟩ := channel u m
  have t : j = .P ∨ flagsAt x r .R = true := by
    rcases h with a|a
    · have q : Angular.Sense.on x.input j = Angular.Sense.on x.input .P :=
        w.legal.symm.trans (Dock.trigger a)
      exact Or.inl (by simpa only [Angular.Sense.on,flag_eq] using q)
    exact Or.inr a.2
  have b : (fun t => instant x r j (after z x t)) 0 = instant x r j 0 := by simp [after,phase]
  refine ⟨(w.over u m t).leave f e b,?_⟩
  change Aligned x r i z (16*K) ((fun t => instant x r j (after z x t)) 0)
  rw [b]
  exact (w.matching u m).same

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

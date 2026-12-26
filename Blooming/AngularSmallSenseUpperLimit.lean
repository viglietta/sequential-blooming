import Blooming.AngularSmallSenseUpperBox
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

open Filter Topology
open Plan.MeshCert.Past (Limits)
open Realize (atCorner)
open Cert.Ref Cert.Ref.PanelB

private theorem atOne (x : PhysicalTest.Point) : atCorner x 1 = (196,100,1230) := by
  change P x (node 1) - P x O = _
  rw [PanelB.origin]
  simp only [node,old,PanelB.mk,PanelB.neg,nu x 0,nu x 100,nu x 1000]
  norm_num

private theorem atExtra (x : PhysicalTest.Point) : atCorner x 18 = (196,100,2230) := by
  change P x (node 18) - P x O = _
  rw [PanelB.extra,PanelB.origin]
  norm_num

theorem stable_upper {α : Type} {ℱ : Filter α} {x : PhysicalTest.Point} {F : α → Sample}
    (box : Cert.Brackets Cert.Ref.bounds x) (s : Limits ℱ F x) :
    ∀ᶠ i in ℱ, UpperBox (F i) := by
  have l := (s.legacy box).corners
  have p : Tendsto (fun i => pos (F i) 1) ℱ (𝓝 (atCorner x 1)) := l 1 (by decide)
  have q : Tendsto (fun i => pos (F i) 18) ℱ (𝓝 (atCorner x 18)) := l 18 (by decide)
  rw [atOne] at p
  rw [atExtra] at q
  filter_upwards [
    p.snd_nhds.snd_nhds.eventually (Icc_mem_nhds (by norm_num : (1190:ℝ) < 1230) (by norm_num : (1230:ℝ) < 1270)),
    q.snd_nhds.snd_nhds.eventually (Icc_mem_nhds (by norm_num : (2200:ℝ) < 2230) (by norm_num : (2230:ℝ) < 2260)),
    q.snd_nhds.fst_nhds.eventually (Icc_mem_nhds (by norm_num : (99:ℝ) < 100) (by norm_num : (100:ℝ) < 101))]
    with i a b c
  exact ⟨a,b,c⟩

theorem uniform_upper : Forge.Uniform UpperBox :=
  Forge.lift_samples UpperBox (fun _ _ box s => stable_upper box s)

end Local
end
end Bloom.Angular.Sense

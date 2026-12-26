import Blooming.AngularSmallSenseExact
import Blooming.PanelErrorVec
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

variable {f g : α → V} {r : V} {b : α → ℝ} {p : α → ℕ}

theorem axis_pair
    (s : Tendsto f ℱ (𝓝 r))
    (e : ∀ i, dir (f i) = g i)
    (h : ∀ i, Normalized (f i) (p i))
    (k : Tendsto (fun i => Scale.dyadic (p i)) ℱ (𝓝 0))
    (u : ∀ i, Scale.dyadic (p i) ≤ |b i|) :
    Close ℱ b f g r := by
  have n := length_limit k (a:=f) (Eventually.of_forall h)
  have m : Near ℱ b (fun _ => 1) (fun i => mag (f i)) 1 := by
    refine ⟨tendsto_const_nhds,n,10^9,by norm_num,Eventually.of_forall fun i => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (h i).2)]
    linarith only [(h i).1,u i]
  have z : Close ℱ b (fun i => (1:ℝ) • f i) (fun i => (mag (f i))⁻¹ • f i) ((1:ℝ) • r) := by
    simpa only [inv_one] using (Close.same b s).smul (m.inv one_ne_zero)
  have t : (fun i => (mag (f i))⁻¹ • f i) = g := by
    funext i
    rw [←e,dir,one_div]
  rw [t] at z
  simpa only [one_smul] using z

end
end Bloom.Plan.MeshCert.Accuracy

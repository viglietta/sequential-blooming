import Blooming.PanelMapped
import Blooming.AngularSmallSenseBoxLimit
import Blooming.PanelResponse
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
open Realize Target
open Cert.Ref.Panel (pt U)
open Cert.Ref (bounds)
open Pattern
namespace Trend
variable (g : Trend ℱ c X v)

open Trace (Flag)
open Angular.Fan (transport_sub transport_smul)

open Angular.Sense.Local
variable {s : ∀ i, Fin (dim (X i)) → Time}

theorem lateral {x : Sample} {t : ℚ} (p : 0 < t) (k : t ≤ 1/4096)
    (e : x.seed = Forge.output t x.input) (b : Local.Box x)
    (s : Fin (dim x) → Time) :
    |dot x.axes.R (tip4 x s) - dot x.axes.R (x.ptAt 4)| ≤ 20000000 * |x.t^6| ∧
    |dot x.axes.D (tip4 x s) - dot x.axes.D (x.ptAt 4)| ≤ 20000000 * |x.t^6| := by
  have a := generated_signal p k e s (x.ptAt 4) (W4 x).2
  obtain ⟨y,r,h,l,_⟩ := a
    (abs_le.mpr (by constructor <;> linarith only [b.tip]))
    (abs_le.mpr (by constructor <;> linarith only [b.high]))
  have same : tip4 x s = y := by
    apply ((body x).action.inject s ((body x).tree.path (origin x.input)) _ _).mp
    exact ((body x).common s (wall x.input) (origin x.input) (x.ptAt 4)).trans r
  have m : τ t x.input = x.t := by rw [Sample.t,e];rfl
  rw [same,abs_of_nonneg (by positivity : 0 ≤ x.t^6)]
  rw [Solid.dot_diff,m] at h l
  exact ⟨h,l⟩

include g
theorem tip_change (s : ∀ i, Fin (dim (X i)) → Time) :
    Near ℱ (precision X) (fun i => dot (X i).axes.R (tip4 (X i) (s i)))
      (fun i => dot (X i).axes.R ((X i).ptAt 4)) (dot (arm v) (pt v Cert.Ref.Tangent.D4)) ∧
    Near ℱ (precision X) (fun i => dot (X i).axes.D (tip4 (X i) (s i)))
      (fun i => dot (X i).axes.D ((X i).ptAt 4)) (dot (Accuracy.side v) (pt v Cert.Ref.Tangent.D4)) := by
  have u := (Local.stable g.box g.past).mono fun i b =>
    lateral (g.pos i) ((g.lim i).trans Forge.limit_le) (g.eq i) b (s i)
  exact ⟨⟨tend_dot g.axis_R.left (g.tracked s),tend_dot g.axis_R.left g.corner4.left,
    20000000,by norm_num,u.mono fun _ a => a.1⟩,
    ⟨tend_dot g.axis_D.left (g.tracked s),tend_dot g.axis_D.left g.corner4.left,
    20000000,by norm_num,u.mono fun _ a => a.2⟩⟩

end Trend
end
end Bloom.Plan.MeshCert.Accuracy

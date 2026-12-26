import Blooming.PanelSwivelArc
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

theorem sites {s : ∀ i, Fin (dim (X i)) → Time}
    (d : Close ℱ (shift X) (fun i => viewed (X i) (s i) 4) (fun _ => pt truth tip) (pt truth tip))
    (e : Close ℱ (shift X) (fun i => viewed (X i) (s i) 22) (fun _ => pt truth Secant.end22)
      (pt truth Secant.end22)) (c : α → ℚ) :
    ∀ᶠ i in ℱ, s i (Contact.high (X i)) = time.finish → UpperSite22 (X i) (refAt c X i) (s i) := by
  rw [←Secant.stage_end22] at e
  have u := (e.sensor (refAt c X)).left.eventually (le_mem_nhds Secant.sensor_22)
  have y := ((Near.const ℱ (shift X) 4230).sub d.z).left
  have v := (d.edge (refAt c X)).left.abs
  have b := ((Near.const ℱ (shift X) 4230).sub e.z).left.abs
  have t := (e.edge (refAt c X)).left.abs
  have q : Trial.edge truth (pt truth tip) = 0 := Reference.at_root.2.2.1
  rw [Secant.stage_end22] at b t
  rw [q,abs_zero] at v
  filter_upwards [u,y.eventually (le_mem_nhds Secant.tip_height.1),
    y.eventually (ge_mem_nhds Secant.tip_height.2),v.eventually (ge_mem_nhds zero_lt_one),
    b.eventually (ge_mem_nhds Secant.cap_height),t.eventually (ge_mem_nhds Secant.cap_shade)]
      with i hu hy hz hv hb ht op
  exact ⟨op,hu,⟨hy,hz⟩,hv,hb,ht⟩

variable {a : α → ℝ}
theorem close_twist {p : α → V} {w : V}
    (z : Close ℱ (shift X) y (fun _ => 0) 0)
    (u : Near ℱ (shift X) a (fun _ => 0) 0)
    (t : Close ℱ (shift X) p (fun _ => w) w) :
    Close ℱ (shift X) (fun i => Release.twist (y i) (a i) (p i)) (fun _ => w) w := by
  have v := (Close.const ℱ (shift X) pole).zero_smul u
  have r := z.add (v.apply_turn (t.sub z))
  have e : (0:V) + turn 0 1 (w-0) = w := by ext <;> simp [turn,cross]
  exact r.change (fun _ => by rw [turn_scale,one_mul];rfl) (fun _ => e) e

include g
theorem angle_small (e : ∀ i, |a i| ≤ |travel (c i) (X i).input|) :
    Near ℱ (shift X) a (fun _ => 0) 0 := by
  have u : ∀ᶠ i in ℱ, |a i| ≤ shift X i := by
    filter_upwards [g.fine] with i f
    unfold shift
    rw [g.generated_scale]
    exact (e i).trans ((abs_of_pos (f.travel_pos _)).le.trans (f.travel_nu _))
  refine ⟨?_,tendsto_const_nhds,1,zero_le_one,u.mono fun i t => ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g.shift_zero
      (Eventually.of_forall fun _ => dist_nonneg)
      (u.mono fun i h => by simpa only [Real.dist_eq,sub_zero] using h)
  rw [sub_zero,one_mul]
  exact t.trans (le_abs_self _)

theorem pivot_shift (h : 0 ≤ K) (b : ∀ i, mag (y i) ≤ budget (c i) K (X i)) :
    Close ℱ (shift X) y (fun _ => 0) 0 := by
  have t : Close ℱ (precision X) y (fun _ => 0) 0 :=
    ⟨g.shifted_zero h (fun i => (small_comp (b i)).1),
      g.shifted_zero h (fun i => (small_comp (b i)).2.1),
      g.shifted_zero h (fun i => (small_comp (b i)).2.2)⟩
  exact t.aspect

end
end Bloom.Plan.MeshCert.Accuracy.Swivel

import Blooming.AngularSmallSenseBendRate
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

namespace Dock
open Scale

def twist (d : ℝ) : V → V := turn axle (-d)
theorem twist_zero (d : ℝ) : twist d 0 = 0 := by
  change turn _ _ 0 = 0
  ext <;> simp [turn,cross]
theorem twist_none (p : V) : twist 0 p = p := by
  simp [twist,turn]
private theorem still_here (p : V) : turn 0 1 p = p := by ext <;> simp [turn,cross]

structure Pitch (x : Sample) (z : ℚ) (K : ℝ) (u : Fin (dim x) → Time)
    (d : ℝ) : Prop where
  range : 0 ≤ d ∧ d ≤ 100*nu (cap x.input) (τ z x.input)
  base : Base x u
  position : ∃ t, Trend.Viewing x t ∧
    Offset x.input z K (prefixQ x u) (fun p => twist d (prefixQ x t p))

theorem pitch_none (x : Sample) (z : ℚ) {K : ℝ} (k : 0 ≤ K) :
    Pitch x z K (time.rest (idle x.input)) 0 := by
  have m := station_rest (x:=x) (idle_compute x.input)
  obtain ⟨t,v,e⟩ := (Dock.observed x z K m k).nearby
  have b := x.profile.scale.budget.le
  have p : 0 ≤ cap x.input := b
  exact ⟨⟨le_rfl,by unfold nu;positivity⟩,m.base,⟨t,v,by simpa only [twist_none] using e⟩⟩

variable {K : ℝ} {d : α → ℝ} {y : ∀ i, Fin (dim (X i)) → Time}

structure Adjustment (ℱ : Filter α) (X : α → Sample)
    (s y : ∀ i, Fin (dim (X i)) → Time) (d : α → ℝ) (e : α → V) : Prop where
  rotate : ∀ i p, viewQ (X i) (s i) p = twist (d i) (viewQ (X i) (y i) p) + e i
  angle : Near ℱ (shift X) d (fun _ => 0) 0
  offset : Close ℱ (precision X) e (fun _ => 0) 0

theorem setup (h : Trend ℱ c X truth) (k : 0 ≤ K) (q : ∀ i, Pitch (X i) (c i) K (s i) (d i)) :
    ∃ (y : ∀ i, Fin (dim (X i)) → Time) (e : α → V), (∀ i, Trend.Viewing (X i) (y i)) ∧ Adjustment ℱ X s y d e := by
  choose y w m using fun i => (q i).position
  unfold Offset at m
  choose e a b f t using m
  have r (i : α) : d i ≤ 100*shift X i := by
    unfold shift
    rw [h.generated_scale]
    exact (q i).range.2
  have l := (tendsto_const_nhds (x:=(100:ℝ))).mul h.shift_zero
  rw [mul_zero] at l
  refine ⟨y,e,w,t,⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    (fun i => (q i).range.1) r,tendsto_const_nhds,100,by norm_num,Eventually.of_forall ?_⟩,
    ⟨h.shifted_zero k a,h.shifted_zero k b,h.shifted_zero k f⟩⟩
  intro i
  rw [sub_zero,abs_of_nonneg (q i).range.1]
  exact (r i).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

namespace Adjustment
variable {e : α → V} (a : Adjustment ℱ X s y d e)
variable {P Q : α → V} {p : V}
include a
theorem exact_turn (g : Close ℱ (precision X) (fun i => viewQ (X i) (y i) (P i)) Q p) :
    Close ℱ (precision X) (fun i => viewQ (X i) (s i) (P i))
      (fun i => twist (d i) (Q i)) p := by
  have j := Close.same (precision X)
    ((Close.const _ _ axle).zero_smul (a.angle.neg.change (fun _ => rfl) (fun _ => neg_zero) neg_zero)).left
  exact ((j.apply_turn g).add a.offset).change
    (fun i => by rw [turn_as];exact (a.rotate _ _).symm)
    (fun i => by rw [add_zero,turn_as];rfl)
    (by rw [add_zero,still_here])

theorem rough (g : Close ℱ (shift X) (fun i => viewQ (X i) (y i) (P i)) Q p) :
    Close ℱ (shift X) (fun i => viewQ (X i) (s i) (P i)) Q p := by
  have j := (Close.const _ _ axle).zero_smul (a.angle.neg.change (fun _ => rfl) (fun _ => neg_zero) neg_zero)
  exact ((j.apply_turn g).add a.offset.aspect).change
    (fun i => by rw [turn_as];exact (a.rotate _ _).symm)
    (fun _ => by rw [add_zero,still_here])
    (by rw [add_zero,still_here])

end Adjustment
end Dock
end
end Bloom.Plan.MeshCert.Accuracy

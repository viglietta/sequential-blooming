import Blooming.AngularSmallSenseCaps
import Blooming.PanelPrefix
namespace Bloom.Plan.MeshCert.Accuracy
noncomputable section
open Spatial Angular.Sense Angular.Fan Angular.Fan.Round
open Target Realize Filter Topology
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Cert.Ref
open Cert.Ref.Panel (U pt)
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}

open Pattern Angular.Sense.Local
abbrev shift (X : α → Sample) := fun i => Scale.nu (cap (X i).input) (X i).t

theorem shift_bounds (x : Sample) :
    0 ≤ x.t^6 ∧ x.t^6 ≤ Scale.kappa x.t ∧
      Scale.kappa x.t ≤ Scale.nu (cap x.input) x.t := by
  have s := x.profile.scale
  have p : 0 ≤ x.t := s.pos.le
  have q : x.t ≤ 1 := s.tiny.trans s.unit
  refine ⟨pow_nonneg p _,pow_le_pow_of_le_one p q (by decide : 3 ≤ 6),?_⟩
  exact (pow_le_pow_of_le_one p q (by decide : 2 ≤ 3)).trans
    (le_mul_of_one_le_left (sq_nonneg _) s.big)

theorem Trend.shift_zero (h : Trend ℱ c X v) :
    Tendsto (shift X) ℱ (𝓝 0) := by
  have a := h.tend.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
  · intro i
    exact mul_nonneg (X i).profile.scale.budget.le (sq_nonneg _)
  intro i
  have e : (X i).t = τ (c i) (X i).input := by rw [Sample.t,h.eq i];rfl
  unfold shift
  rw [e]
  exact (Instrument.small (h.pos i) ((h.lim i).trans (Forge.limit_le.trans (by norm_num)))
    (X i).input).nu_limit

theorem Near.aspect {f g : α → ℝ} {r : ℝ} (h : Near ℱ (precision X) f g r) :
    Near ℱ (shift X) f g r := by
  obtain ⟨a,b,e⟩ := h.bound
  refine ⟨h.left,h.right,a,b,e.mono fun i m => ?_⟩
  have t := shift_bounds (X i)
  have u : |precision X i| ≤ |shift X i| :=
    (abs_of_nonneg t.1).le.trans ((t.2.1.trans t.2.2).trans (le_abs_self _))
  exact m.trans (mul_le_mul_of_nonneg_left u b)

theorem Close.aspect {f g : α → V} {r : V} (h : Close ℱ (precision X) f g r) :
    Close ℱ (shift X) f g r := ⟨h.x.aspect,h.y.aspect,h.z.aspect⟩

theorem aspect_error (h : Trend ℱ c X v) {f g : α → ℝ} {r : ℝ}
    (m : Near ℱ (shift X) f g r) {a : ℝ} (p : 0 < a) :
    ∀ᶠ i in ℱ, |f i-g i| ≤ allowance (c i) * Scale.nu (cap (X i).input) (τ (c i) (X i).input) / a := by
  obtain ⟨K,hk,m⟩ := m.bound
  filter_upwards [m,h.allow.eventually (eventually_ge_atTop (a*K)),h.fine] with i t u y
  apply t.trans
  rw [le_div_iff₀ p]
  have l : (X i).t = τ (c i) (X i).input := by rw [Sample.t,h.eq i];rfl
  have b : 0 ≤ Scale.nu (cap (X i).input) (τ (c i) (X i).input) :=
    mul_nonneg (y.tiny _).budget.le (sq_nonneg _)
  unfold shift
  rw [l,abs_of_nonneg b]
  linarith only [mul_le_mul_of_nonneg_right u b]

end
end Bloom.Plan.MeshCert.Accuracy

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace Bloom.Pause
noncomputable section

def A (M K : ℝ) := M + K
def B (M K : ℝ) := 6 * M / 5 + K
def stop (M K Δ : ℝ) := Δ / B M K

def L (M K T z e : ℝ) := T + e - A M K * z
def U (M K T z e : ℝ) := T + e - 1 / 4 - B M K * z
def J (M W : ℝ) := M / 20 + W

def Lm (M K T : ℝ) := T - A M K - 1 / 8
def Le (T : ℝ) := T + 1 / 8
def Um (T : ℝ) := T + 1 / 8
def Ue (M K T : ℝ) := T - B M K - 1 / 8

def Ordinary (M K T z e : ℝ) : Prop :=
  1 / 8 ≤ L M K T z e - Lm M K T ∧
  1 / 8 ≤ Um T - U M K T z e ∧
  -(121 / 100) * M ≤ U M K T z e ∧ U M K T z e ≤ M / 100

variable {M K T Δ : ℝ}

theorem middle {W : ℝ} (hM : 0 < M) (hW : |W| ≤ M / 20000) :
    49 * M / 1000 < J M W := by
  unfold J
  linarith only [hM, (abs_le.mp hW).1]

theorem rectangle (hT : 1 ≤ T) (hΔ : 2 ≤ Δ) (hK : T + Δ ≤ K)
    (hM : 100 * (K + 1) < M) {z e : ℝ}
    (hz : stop M K Δ ≤ z) (hz' : z ≤ 1) (he : 0 ≤ e) (he' : e ≤ Δ) :
    Ordinary M K T z e := by
  have ha : 0 ≤ A M K := by
    unfold A
    linarith
  have hb : 0 < B M K := by
    unfold B
    linarith
  have hAz : A M K * z ≤ A M K := by
    simpa using mul_le_mul_of_nonneg_left hz' ha
  have hBz : B M K * z ≤ B M K := by
    simpa using mul_le_mul_of_nonneg_left hz' hb.le
  have hlow : Δ ≤ B M K * z := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp hz
  unfold Ordinary L U Lm Um
  unfold B at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def OnRoute (M K Δ z e : ℝ) : Prop :=
  (stop M K Δ ≤ z ∧ z ≤ 1 ∧ e = Δ) ∨ (z = 1 ∧ 0 ≤ e ∧ e ≤ Δ)

theorem one_pause (hT : 1 ≤ T) (hΔ : 2 ≤ Δ) (hK : T + Δ ≤ K)
    (hM : 100 * (K + 1) < M) :
    0 < stop M K Δ ∧ stop M K Δ < 1 ∧
    1 / 8 ≤ L M K T (stop M K Δ) Δ - Le T ∧
    1 / 8 ≤ Um T - U M K T (stop M K Δ) Δ ∧
    1 / 8 ≤ L M K T 1 0 - Lm M K T ∧
    1 / 8 ≤ Ue M K T - U M K T 1 0 ∧
    (∀ z e, OnRoute M K Δ z e → Ordinary M K T z e) ∧
    (∀ W, |W| ≤ M / 20000 → 49 * M / 1000 < J M W) := by
  have hm : 0 < M := by linarith
  have hd : 0 < Δ := by linarith
  have hb : 0 < B M K := by
    unfold B
    linarith
  have hs : stop M K Δ < 1 := by
    unfold stop
    apply (div_lt_iff₀ hb).mpr
    unfold B
    linarith
  have hstop : A M K * stop M K Δ ≤ Δ - 1 / 4 := by
    unfold stop
    rw [← mul_div_assoc, div_le_iff₀ hb]
    unfold A B
    linarith only [mul_le_mul_of_nonneg_left hΔ hm.le, hM, hm]
  have hstart := rectangle hT hΔ hK hM le_rfl hs.le hd.le le_rfl
  refine ⟨div_pos hd hb, hs, ?_, hstart.2.1, ?_, ?_, ?_, fun _ hW => middle hm hW⟩
  · unfold L Le
    linarith only [hstop]
  · unfold L Lm
    linarith
  · unfold Ue U
    linarith
  · intro z e hr
    rcases hr with ⟨hz, hz', rfl⟩ | ⟨rfl, he, he'⟩
    · exact rectangle hT hΔ hK hM hz hz' hd.le le_rfl
    · exact rectangle hT hΔ hK hM hs.le le_rfl he he'

end
end Bloom.Pause

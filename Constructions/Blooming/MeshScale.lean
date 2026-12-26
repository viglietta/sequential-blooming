import Blooming.MeshEnds
import Blooming.ScaleBudget

namespace Bloom.Mesh
noncomputable section
variable {n : Nat} {a t c B S : ℝ}

theorem within_budget {f : Frame n} (p : 0 < a) (q : a ≤ 2)
    (scale : Scale.Small B c t) (tiny : c ≤ 1/4096) (size : S ≤ B)
    (weights : f.mass ≤ Scale.sigma S t) : f.Small a (Scale.kappa t) := by
  have h : 0 < Scale.kappa t := pow_pos scale.pos 3
  have b := (scale.spacing size (D:=B) le_rfl scale.budget.le).1
  have r := (div_le_iff₀ h).mp (b.trans (scale.Bt.trans tiny))
  exact ⟨p,q,h,pow_le_one₀ scale.pos.le (scale.tiny.trans scale.unit),
    weights.trans (by linarith only [r])⟩

theorem from_test {m : Nat} {A : Type} (test : Logic.Test m A)
    (f : Envelope.Fan n) (p : 0 < a) (q : a ≤ 2)
    (scale : Scale.Small (MachineGraph.scaleBudget test) c t) (tiny : c ≤ 1/4096)
    (weights : sumTo f.coeff n ≤ Scale.sigma (Scale.weightTotal test) t) :
    (frame f).Small a (Scale.kappa t) :=
  within_budget p q scale tiny (Scale.ranges test).2.1 ((cost f).trans weights)

def perturb (f : Envelope.Fan n) (w z m : Fin n → ℝ)
    (pos : ∀ i, 0 < w i)
    (slopes : ∀ i, 16/100 < m i ∧ m i < 17/100)
    (intercepts : ∀ i, 788 < z i ∧ z i < 792)
    (samples : ∀ i, ∀ r : ℝ, r = 788 ∨ r = 832 →
      |(r-z i)*m i - f.D r i| ≤ f.δ/4) : Frame n where
  D := fun r i => (r-z i)*m i
  β := w
  start := z
  slope := m
  pos := pos
  inc := slopes
  band := intercepts
  line _ _ := rfl
  strict r l u i j h := by
    let a := f.perturbed (r:=788) le_rfl (by norm_num) (fun i => (788-z i)*m i)
      (fun i => samples i 788 (.inl rfl))
    let b := f.perturbed (r:=832) (by norm_num) le_rfl (fun i => (832-z i)*m i)
      (fun i => samples i 832 (.inr rfl))
    have g : (788-z j)*m j < (788-z i)*m i := a.desc i j h
    have k : (832-z j)*m j < (832-z i)*m i := b.desc i j h
    rcases l.eq_or_lt with e|e
    · rwa [← e]
    linarith only [mul_le_mul_of_nonneg_left g.le (sub_nonneg.mpr u),
      mul_lt_mul_of_pos_left k (sub_pos.mpr e)]

end
end Bloom.Mesh

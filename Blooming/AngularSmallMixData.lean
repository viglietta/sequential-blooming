import Blooming.AngularSmallMixOrder
import Blooming.CornerBoxSeedTip

namespace Bloom.Plan.EmitPlane.Instrument.Blend
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {c : ℚ} {v : Fixed} {p : Nat} {y z : ℚ}

def applyTo (c : ℚ) (v : Fixed) (d : Setup) (y : ℚ) : Setup :=
  {d with pMix := l c v y,rMix := r c v y}

def fit (c : ℚ) (v : Fixed) (d : Setup) (y h : ℚ) :=
  align c v (applyTo c v d y) h

theorem mix_test (pos : 0 < c) (lim : c ≤ 1/4096) (v : Fixed) (e : Band y) :
    (0 ≤ (l c v y:ℝ) ∧ (l c v y:ℝ) ≤ 999/1000) ∧
    (0 ≤ (r c v y:ℝ) ∧ (r c v y:ℝ) ≤ 999/1000) :=
  ⟨weight (by unfold digits demand;omega) (shift pos lim v e).2,
    weight (by unfold digits demand;omega) e.good⟩

theorem split_general (c : ℚ) (v : Fixed) (d : Setup)
    (m : (0 ≤ (d.pMix:ℝ) ∧ (d.pMix:ℝ) ≤ 999/1000) ∧
      (0 ≤ (d.rMix:ℝ) ∧ (d.rMix:ℝ) ≤ 999/1000)) :
    MeshCert.Probe.splitTest (build c v d) = true := by
  rw [MeshCert.Probe.split_iff]
  have u := parent (digits c v) (by unfold digits demand;omega)
  have z : 0 ≤ (parentMag (digits c v):ℝ) ∧ (parentMag (digits c v):ℝ) ≤ 1/1000 := by
    constructor <;> linarith only [u]
  exact ⟨z,m.1,m.2⟩

end
end Bloom.Plan.EmitPlane.Instrument.Blend

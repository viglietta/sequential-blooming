import Blooming.EmitPlaneMoves
namespace Bloom.Angular.Sense.Pass
open Logic Pattern
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Scale Reading
open Spatial (Time)
noncomputable section
variable {v : Fixed} {c : ℚ}

def buffered (c : ℚ) (v : Fixed) (f : Factors v) :=
  valid c v f ∧ eps (τ c v) * (leftDrop (register v) + 1/8) ≤ signalL c v f

theorem binary (pos : 0 < c) {y : Bits v} (a : Entry (register v) y) :
    buffered c v (fractions v y) := by
  have e : 0 ≤ eps (τ c v) := (rates pos v).positive.le
  have b := entry_ordinary a
  have l := legal (v:=v) (z:=0) pos le_rfl zero_le_one b b
  have r : between (v:=v) (fractions v y) (fractions v y) 0 = fractions v y := by
    funext i; simp [between,Reading.mix]
  rw [r] at l
  refine ⟨l,?_⟩
  have k := entry_left c v (p:=panel c v) (Reference.triangle_ok _) y
  have u := mul_le_mul_of_nonneg_left (large (graph v).bounds (p:=.entry) a).1 e
  rw [mul_add,add_comm,← le_sub_iff_add_le]
  exact u.trans_eq k.symm

theorem pause_shift (v : Fixed) (z : Time) (p : Forge.allowed v .entry z) :
    Forge.allowed v .ordinary z ∧
    leftDrop (register v) + 1/8 ≤
      (Plan.scene (register v) (Compact.stop v.b) (Compact.spare v.m v.G.length)
        (Compact.finalBits v.G v.a v.b) .ordinary z.val).left := by
  let a := Plan.scene (register v) (Compact.stop v.b) (Compact.spare v.m v.G.length)
    (Compact.finalBits v.G v.a v.b)
  have h : (a .ordinary z.val).left = leftDrop (register v) + (a .entry z.val).left := by
    simp only [a,Plan.scene,Gaps.between,ideal,lo,Reading.fraction,leftDrop,Reading.mix]
    push_cast
    ring
  have j := (add_le_add_right p.1.1 (leftDrop (register v))).trans_eq h.symm
  refine ⟨⟨⟨?_,p.1.2⟩,p.2⟩,j⟩
  exact (le_add_of_nonneg_left (drop_range _).1.le).trans j

theorem frozen_buffer (pos : 0 < c) {z : Time} (p : Forge.allowed v .entry z) :
    buffered c v (remaining (v:=v) (Forge.push v (Forge.chosen v) .z z)) := by
  obtain ⟨r,k⟩ := pause_shift v z p
  refine ⟨resumed pos r,?_⟩
  rw [between_turn,released,released_time,(readings ..).1]
  exact mul_le_mul_of_nonneg_left k (rates pos v).positive.le

end
end Bloom.Angular.Sense.Pass

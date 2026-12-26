import Blooming.EmitPlaneReadings

namespace Bloom.Angular.Sense.Pass
open Logic Pattern
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Scale Reading
open Spatial (Time)
noncomputable section

variable {v : Fixed} {c : ℚ} {L : ℝ}

open Spatial (Solid Panel.hinge time)

abbrev Position (v : Fixed) := Slot (v.m+2) (Compact.Aux v.m v.G.length)

def ratio {n : ℕ} (y : Pose n) (i : Fin n) (z : Time) :=
  if y i then 1-z.val else z.val

theorem ratio_bounds {n : ℕ} (y : Pose n) (i : Fin n) (z : Time) :
    0 ≤ ratio y i z ∧ ratio y i z ≤ 1 := by
  unfold ratio
  split
  · exact ⟨sub_nonneg.mpr z.property.2,sub_le_self _ z.property.1⟩
  exact z.property

theorem progress {n : ℕ} (y : Pose n) (i : Fin n) (z : Time) (j : Fin n) :
    1 - (Solid.put (time.rest y) i z j).val =
      Reading.mix (ratio y i z) (bit (!y j):ℝ) (bit (!toggle y i j):ℝ) := by
  by_cases e : j = i
  · subst j
    cases h : y i <;> simp [Solid.put,toggle,ratio,h,bit,Reading.mix]
  cases h : y j <;> simp [Solid.put,toggle,e,Clock.rest,h,bit,Reading.mix,
    show time.finish.val = 1 from rfl,show time.start.val = 0 from rfl]

abbrev switched (v : Fixed) (b : Bits v) (i : Position v) :=
  (view (register v) (toggle (Route.set (register v) Route.work b) (coord (register v) i))).bits

theorem between_turn (v : Fixed) (b : Bits v) (i : Position v) (z : Time) :
    remaining (v:=v) (Forge.push v b i z) =
      between (v:=v) (fractions v b) (fractions v (switched v b i))
        (ratio (Route.set (register v) Route.work b) (coord (register v) i) z) := by
  funext j
  have a := unfolded (register v) (Route.set (register v) Route.work b) j
  simp only [Route.set,view_write] at a
  unfold Forge.push remaining between fractions switched
  rw [progress,a,unfolded]
  rfl

theorem through_valid (pos : 0 < c) (v : Fixed) (b : Bits v) (i : Position v) (z : Time)
    (e : Ordinary (register v) b) (p : Ordinary (register v) (switched v b i)) :
    valid c v (remaining (v:=v) (Forge.push v b i z)) := by
  rw [between_turn]
  exact legal pos (ratio_bounds ..).1 (ratio_bounds ..).2 e p

theorem released (v : Fixed) :
    switched v (Forge.chosen v) .z =
      Plan.excess (Compact.stop v.b) (Compact.spare v.m v.G.length)
        (Compact.finalBits v.G v.a v.b) := by
  rw [switched,Forge.chosen,← Plan.select_eq,Route.set,view_write]

theorem released_time (v : Fixed) (z : Time) :
    ratio (Route.set (register v) Route.work (Forge.chosen v)) (coord (register v) .z) z =
      z.val := by
  simp [ratio,Route.set,Forge.chosen,Plan.loaded,value,physical,Logic.put]

theorem resumed (pos : 0 < c) {z : Time} (p : Forge.allowed v .ordinary z) :
    valid c v (remaining (v:=v) (Forge.push v (Forge.chosen v) .z z)) := by
  rw [between_turn,released,released_time]
  exact release pos p

end
end Bloom.Angular.Sense.Pass

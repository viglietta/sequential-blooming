import Blooming.AngularSmallTravel
import Blooming.AngularSmall71

namespace Bloom.Hull71
open Spatial Realize
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 200000

def tail : List (Fin 70) := (Angular.Fan.data signs).tail

theorem length_tail : tail.length = 55 := by rfl

theorem short_tail : Angular.shortChain data tail (10^200) = true := by exact rfl

theorem motion_at {d : Plan.IntegerHull.Data 54} (s : d.raw.Signs)
    (p : Angular.Fan.Pins s 10000) (l : List (Fin 70)) (e : l.length = 55)
    (h : Angular.shortChain d l (10^200) = true)
    (z : Fin 70 → Time) (x : V) :
    mag (s.body.action.place z l x - x) * (10:ℝ)^200 ≤ 550055 * (1+mag x) := by
  have u := Angular.short_displacement s l h (Nat.one_le_pow 200 10 (by decide)) p z x
  rw [e, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,show (55:ℝ)*(1+10000) = 550055 by norm_num] at u
  exact u

theorem motion (z : Fin 70 → Time) (x : V) :
    mag (signs.body.action.place z tail x - x) * (10:ℝ)^200 ≤ 550055 * (1+mag x) :=
  motion_at (d:=data) signs (Angular.checkedPins (d:=data) signs verified ready)
    tail length_tail short_tail z x

end
end Bloom.Hull71

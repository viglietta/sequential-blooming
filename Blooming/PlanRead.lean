import Blooming.PlanInput
import Blooming.ReadingForward

namespace Bloom.Plan
open Logic Reading
noncomputable section
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)
    (f : Word m) (i : A) (a : A → Bool)

def scene (p : Phase) (z : ℝ) :=
  (ideal t p (loaded f i a)).between (ideal t p (excess f i a)) z

def level (z : ℝ) :=
  mix z (upper t (loaded f i a)) (upper t (excess f i a))

variable {t f i a}
theorem lower_pair (p : Spare.Prepared t f i a) :
    low t (loaded f i a) = 8*((t.T:ℤ)+Spare.weight t i) ∧
    low t (excess f i a) = 8*((t.T:ℤ)+Spare.weight t i-M t-K t) := by
  have e : ell t (excess f i a) = t.T + Spare.weight t i := p.excess
  have d : ell t (loaded f i a) = t.T + Spare.weight t i := p.excess
  simp only [low,d,e,Nat.cast_add]
  simp [loaded,excess,Logic.put,imb_encode,encode,bit,p.startOff,M]
  ring

theorem upper_pair (p : Spare.Prepared t f i a) :
    high t (loaded f i a) = 8*((t.T:ℤ)+Spare.weight t i)-2 ∧
    high t (excess f i a) = 8*((t.T:ℤ)+Spare.weight t i-6*fifth t-K t)-2 := by
  have e : ell t (excess f i a) = t.T + Spare.weight t i := p.excess
  have d : ell t (loaded f i a) = t.T + Spare.weight t i := p.excess
  simp only [high,d,e,Nat.cast_add]
  simp [loaded,excess,Logic.put,imb_encode,encode,bit,p.endOn]
  ring

theorem level_eq (p : Spare.Prepared t f i a) (z : ℝ) :
    level t f i a z = Pause.U (M t) (K t) t.T z (Spare.weight t i) := by
  simp only [level,mix,upper,(upper_pair p).1,(upper_pair p).2,Pause.U,Pause.B,M]
  push_cast; ring

theorem left_eq (p : Spare.Prepared t f i a) (z : ℝ) (b : Phase) :
    (scene t f i a b z).left =
      Pause.L (M t) (K t) t.T z (Spare.weight t i) - (lo t b : ℝ)/8 := by
  simp only [scene,ideal,Gaps.between,Reading.fraction,mix,(lower_pair p).1,(lower_pair p).2,
    Pause.L,Pause.A]
  push_cast; ring

theorem top_eq (t : Test m A) (f : Word m) (i : A) (a : A → Bool) (z : ℝ) (b : Phase) :
    (scene t f i a b z).top = (hi t b:ℝ)/8 - level t f i a z := by
  simp only [scene,ideal,Gaps.between,Reading.fraction,mix,level,upper]
  push_cast; ring

end
end Bloom.Plan

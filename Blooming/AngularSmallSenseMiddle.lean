import Blooming.AngularSmallSenseSides
import Blooming.AngularSmallSenseIndex
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}

variable [DecidableEq A]

def loadM (t : Test m A) : Slot m A → ℝ
  | .aux i => t.weight (.inr (.inr i))
  | _ => M t

def offset (t : Test m A) : Slot m A → ℝ
  | .Y _ => -(M t:ℝ)/10
  | .X _ => (M t:ℝ)/10
  | _ => 0

def middle (t : Test m A) (s : Slot m A) :=
  offset t s + (H t:ℝ)⁻¹ * (rank t s * loadM t s)

def middle₀ (t : Test m A) := (M t:ℝ)/20 - rank t .z*(M t:ℝ)/(H t:ℝ)

omit [DecidableEq A] in
theorem off_sum (t : Test m A) (b : State m A) :
    total (slots t) (fun i => offset t i * channel b i) =
      (M t:ℝ)*((imb b.X:ℝ) - imb b.Y)/10 := by
  rw [total_slots]
  have z : total t.as (fun i => (0:ℝ)* bit (b.aux i)) = 0 := by rw [total_mul,zero_mul]
  simp only [offset,channel]
  rw [z,total_mul _ (-(M t:ℝ)/10),total_mul _ ((M t:ℝ)/10),load,load]
  ring

theorem base_sum (t : Test m A) (b : State m A) :
    total (slots t) (fun i => (rank t i * loadM t i) * channel b i) =
      (Logic.W t b:ℝ) + rank t .z * M t := by
  rw [series,total_slots,total_slots]
  have hp (i : Pair m) : (rank t (.Y i)*loadM t (.Y i))*channel b (.Y i) =
      rank t (.Y i)*term t b (.Y i) := by simp [loadM,channel,term,mul_assoc]
  have hq (i : Pair m) : (rank t (.X i)*loadM t (.X i))*channel b (.X i) =
      rank t (.X i)*term t b (.X i) := by simp [loadM,channel,term,mul_assoc]
  have hr (i : A) : (rank t (.aux i)*loadM t (.aux i))*channel b (.aux i) =
      rank t (.aux i)*term t b (.aux i) := by simp [loadM,channel,term,mul_assoc]
  rw [total_congr hp,total_congr hq,total_congr hr]
  simp only [channel,loadM,term,Int.cast_mul,Int.cast_neg]
  ring

theorem channel_middle (t : Test m A) (b : State m A) :
    total (slots t) (fun i => middle t i * channel b i) + middle₀ t =
    (J t b:ℝ)/(20*H t) := by
  unfold middle
  simp only [add_mul,mul_assoc (H t:ℝ)⁻¹]
  rw [total_add,off_sum,total_mul _ (H t:ℝ)⁻¹,base_sum]
  have g : 0 < (H t:ℝ) := by exact_mod_cast H_pos t
  unfold middle₀ J
  push_cast
  field_simp
  ring

end
end Bloom.Angular.Sense

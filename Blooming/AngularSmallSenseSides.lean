import Blooming.AngularSmallSenseSum
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}

def channel (b : State m A) : Slot m A → ℝ
  | .X i => bit (b.X i)
  | .Y i => bit (b.Y i)
  | .aux i => bit (b.aux i)
  | .z => 1 - (bit b.z:ℝ)

def left (t : Test m A) : Slot m A → ℝ
  | .X i => 4*(fifth t:ℝ) + t.weight (.inl i) + (if i = (t.first,true) then 1/4 else 0)
  | .Y i => 5*(fifth t:ℝ) + t.weight (.inr (.inl i))
  | .aux i => t.weight (.inr (.inr i))
  | .z => (M t:ℝ) + K t

def top (t : Test m A) : Slot m A → ℝ
  | .X i => 6*(fifth t:ℝ) + t.weight (.inl i)
  | .Y i => 5*(fifth t:ℝ) + t.weight (.inr (.inl i)) +
      (-1)*(if i = (t.second,true) then 1/4 else 0)
  | .aux i => t.weight (.inr (.inr i))
  | .z => 6*(fifth t:ℝ) + K t

def left₀ (t : Test m A) := -(9/10:ℝ)*M t*(2*m:ℝ) - (M t + (K t:ℝ))
def top₀ (t : Test m A) := -(11/10:ℝ)*M t*(2*m:ℝ) - (6/5*M t + (K t:ℝ))

theorem channel_left (t : Test m A) (b : State m A) :
    total (slots t) (fun i => left t i * channel b i) + left₀ t = (low t b:ℝ) / 8 := by
  rw [total_slots]
  simp only [left,channel,add_mul,total_add]
  rw [total_mul _ (5*(fifth t:ℝ)),total_mul _ (4*(fifth t:ℝ)),load,load,
    weight,weight,weight,surcharge]
  unfold left₀ low ell M
  push_cast
  ring

theorem channel_top (t : Test m A) (b : State m A) :
    total (slots t) (fun i => top t i * channel b i) + top₀ t = (high t b:ℝ) / 8 := by
  rw [total_slots]
  simp only [top,channel,add_mul,total_add]
  rw [total_mul _ (5*(fifth t:ℝ)),total_mul _ (6*(fifth t:ℝ)),load,load,
    weight,weight,weight]
  simp only [mul_assoc (-1:ℝ)]
  rw [total_mul _ (-1),surcharge]
  unfold top₀ high ell M
  push_cast
  ring

theorem unfolded [DecidableEq A] (t : Test m A) (x : Pose (N t + 16)) (i : Fin (N t)) :
    channel (view t x).bits (slotAt t i) = (bit (!x (idx (.inr i))):ℝ) := by
  have k (u : Slot m A) : channel (view t x).bits u = (bit (!x (coord t u)):ℝ) := by
    have z := read_bit t x u
    cases u <;> simp only [channel,value,physical] at z ⊢ <;> rw [z]
    cases x (coord t .z) <;> norm_num [bit]
  simpa only [coord,num_at] using k (slotAt t i)

end
end Bloom.Angular.Sense

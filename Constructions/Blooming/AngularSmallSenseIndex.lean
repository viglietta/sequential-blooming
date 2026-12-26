import Blooming.AngularSmallSenseSum
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}

def term (t : Test m A) (b : State m A) : Slot m A → ℤ
  | .Y i => M t * bit (b.Y i)
  | .z => -M t * bit b.z
  | .aux i => t.weight (.inr (.inr i)) * bit (b.aux i)
  | .X i => M t * bit (b.X i)

theorem columns (t : Test m A) (b : State m A) :
    terms t b = (slots t).map (term t b) := by
  simp only [slots,terms,List.map_append,List.map_map,List.map_cons,List.map_nil,
    Function.comp_def,term]

theorem cast_total {X : Type} (l : List X) (f : X → ℤ) :
    (((l.map f).sum : ℤ):ℝ) = total l (fun i => (f i:ℝ)) := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.cast_add] at *
    rw [ih]

variable [DecidableEq A]

def rank (t : Test m A) (s : Slot m A) : ℝ := ((slotNum t s).val:ℝ)+1

theorem rank_at (i : Fin (N t)) : rank t (slotAt t i) = (i.val:ℝ)+1 := by rw [rank,num_at]

theorem series (t : Test m A) (b : State m A) :
    (Logic.W t b:ℝ) = total (slots t) (fun s => rank t s * term t b s) := by
  have h : ((terms t b).zipIdx.map fun p => ((p.2:ℤ)+1)*p.1) =
      (slots t).map (fun s => (((slotNum t s).val:ℤ)+1)*term t b s) := by
    rw [columns]
    apply List.ext_getElem
    · simp
    intro i a c
    have hi : i < N t := by simpa only [List.length_map,slots_length] using c
    have e := num_at t ⟨i,hi⟩
    unfold slotAt at e
    simp [e]
  unfold Logic.W Logic.series
  rw [h,cast_total]
  apply total_congr
  intro i
  simp [rank]

theorem selector_rank (t : Test m A) : (slotNum t .z).val = 2*m := by
  let i : Fin (N t) := ⟨2*m,by unfold N;omega⟩
  have e : slotAt t i = .z := by
    have h : ((pairs m).map (Slot.Y (A:=A))).length = 2*m := by simp [pairs_length]
    simp only [slotAt,slots]
    rw [List.getElem_append_left (by simp [i,h]),
      List.getElem_append_left (by simp [i,h]),List.getElem_append_right (by simp [i,h])]
    simp [i,h]
  exact congrArg Fin.val (by rw [← e,num_at] : slotNum t .z = i)

end
end Bloom.Angular.Sense

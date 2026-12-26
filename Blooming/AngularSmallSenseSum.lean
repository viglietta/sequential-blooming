import Blooming.PhysicalLock
import Blooming.AngularSmallMixLegacy

namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}

variable {X : Type}

def total (l : List X) (f : X → ℝ) := (l.map f).sum

theorem total_add (l : List X) (f g : X → ℝ) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem total_mul (l : List X) (q : ℝ) (f : X → ℝ) :
    total l (fun i => q*f i) = q*total l f := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem total_congr {l : List X} {f g : X → ℝ} (e : ∀ i, f i = g i) :
    total l f = total l g := by rw [funext e]

theorem total_slots (t : Test m A) (f : Slot m A → ℝ) :
    total (slots t) f =
      total (pairs m) (fun i => f (.Y i)) + f .z +
      total t.as (fun i => f (.aux i)) + total (pairs m) (fun i => f (.X i)) := by
  simp only [total,slots,List.map_append,List.map_map,List.map_cons,List.map_nil,
    List.sum_append,List.sum_singleton,Function.comp_def]

theorem indexed (t : Test m A) (f : Slot m A → ℝ) :
    total (List.finRange (N t)) (fun i => f (slotAt t i)) = total (slots t) f := by
  have h : (List.finRange (N t)).map (slotAt t) = slots t := by
    apply List.ext_getElem
    · simp [slots_length]
    intro i a c
    simp only [List.getElem_map,List.getElem_finRange,slotAt]
    rfl
  unfold total
  change ((List.finRange (N t)).map (f ∘ slotAt t)).sum = _
  rw [←List.map_map,h]

theorem weight (l : List X) (f : X → Nat) (z : X → Bool) :
    total l (fun i => (f i:ℝ) * bit (z i)) = (sumBits l f z:ℝ) := by
  induction l with
  | nil => simp [total,sumBits]
  | cons i l ih =>
    simp only [total,sumBits,List.map_cons,List.sum_cons,Nat.cast_add] at *
    rw [ih]
    cases z i <;> simp [bit]

theorem load (r : Reg m) :
    total (pairs m) (fun i => (bit (r i):ℝ)) = (imb r:ℝ) + m := by
  suffices ∀ l : List (Fin m), total (l.flatMap fun i => [(i,true),(i,false)])
      (fun i => (bit (r i):ℝ)) =
      (((l.map fun i => bit (r (i,true)) + bit (r (i,false)) - 1).sum:ℤ):ℝ) + (l.length:ℝ) by
    simpa only [List.length_finRange,pairs,imb] using this (List.finRange m)
  intro l
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total,List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      List.map_nil,List.sum_nil,List.length_cons] at *
    rw [ih]
    push_cast
    ring

theorem surcharge (j : Pair m) (r : Reg m) :
    total (pairs m) (fun i => (if i = j then (1:ℝ)/4 else 0) * bit (r i)) =
      (bit (r j):ℝ)/4 := by
  have aux (l : List (Pair m)) (d : l.Nodup) :
      total l (fun i => (if i = j then (1:ℝ)/4 else 0) * bit (r i)) =
        if j ∈ l then (bit (r j):ℝ)/4 else 0 := by
    induction l with
    | nil => simp [total]
    | cons i l ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp d
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih b]
      by_cases e : i = j
      · subst i
        simp [a]
        ring
      simp [e,Ne.symm e]
  rw [aux _ (pairs_nodup _),ite_eq_left (pairs_all _)]

end
end Bloom.Angular.Sense

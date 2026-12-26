import Blooming.LinearWitness
import Blooming.LinearSetup

namespace Bloom.Compact.Linear
open Logic
variable {m n : Nat}

open Target (fee)

theorem triangle {I : Type} (l : List I) (a b c : I → Bool) :
    diff l a c ≤ diff l a b + diff l b c := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [diff_cons,diff_cons,diff_cons]
    by_cases e : a i = b i
    · rw [ite_eq_left e,e]
      omega
    · rw [ite_eq_right e]
      split <;> omega

variable {x y : Pose n} {L : Pose n → Fin n → Prop} {d k : Nat}

theorem flip_edge (e : Motion.Arc L x y) : Flip x y := by
  obtain ⟨j,rfl,_⟩ := e
  exact ⟨j,by simp [toggle],fun i h => by simp [toggle,h]⟩

def skip (i : Fin n) (x : Pose n) : Pose n := fun j => if j = i then true else x j

theorem skip_distance (i : Fin n) (x y : Pose n) :
    Physical.distance (skip i x) (skip i y) + fee i x y = Physical.distance x y := by
  have rule (l : List (Fin n)) (nd : l.Nodup) :
      diff l (skip i x) (skip i y) + (if i ∈ l then fee i x y else 0) = diff l x y := by
    induction l with
    | nil => simp [diff]
    | cons j l ih =>
      obtain ⟨miss,t⟩ := List.nodup_cons.mp nd
      specialize ih t
      rw [diff_cons,diff_cons]
      by_cases eq : j = i
      · subst j
        simp [skip,fee,miss] at *
        omega
      · simp only [List.mem_cons,Ne.symm eq,false_or,skip,eq,ite_false] at *
        omega
  simpa [Physical.distance] using rule (List.finRange n) (List.nodup_finRange _)

theorem lower (i : Fin n) (p : Trace (Motion.Arc L) (fee i) x y d k) :
    Physical.distance (skip i x) (skip i y) + k ≤ d := by
  induction p with
  | stay => simp [Physical.distance]
  | @step a b c r j e _ ih =>
    have one := skip_distance i a b
    have tri : Physical.distance (skip i a) (skip i c) ≤
        Physical.distance (skip i a) (skip i b) + Physical.distance (skip i b) (skip i c) :=
      triangle _ _ _ _
    have eq : Physical.distance a b = 1 := diff_one (flip_edge e)
    omega

theorem required_turns (i : Fin n)
    (p : Trace (Motion.Arc L) (fee i) (folded n) (flat n) d k) :
    n+k ≤ d+1 := by
  have h := lower i p
  have q := skip_distance i (folded n) (flat n)
  have eq : Physical.distance (folded n) (flat n) = n := by
    simp [Physical.distance,diff,folded,flat]
  rw [eq,show fee i (folded n) (flat n) = 1 from rfl] at q
  omega

theorem attach (i : Fin n) (p : Count (Motion.Arc L) (fun _ _ => 1) x y d) :
    ∃ k, Trace (Motion.Arc L) (fee i) x y d k := by
  induction p with
  | stay => exact ⟨_,.stay _⟩
  | step e _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.step e q⟩

end Bloom.Compact.Linear

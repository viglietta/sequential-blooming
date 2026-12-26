import Bloom.PatternUnique
import Bloom.PatternSwitch
import Bloom.Long

namespace Bloom.Pattern
open Logic (Test State N)
variable {m : Nat} {A : Type}

theorem register_size (t : Test m A) :
    (faces (N t)).length = N t+17 ∧ (vertices (N t)).length = 2*N t+30 ∧
    countAt (N t) 1 = 6 ∧ countAt (N t) 3 = 4 ∧ countAt (N t) 2 = 2*N t+20 :=
  ⟨(face_count _).1,vertex_count _,six_and_four _ (by unfold N; omega)⟩

theorem long_size (k : Nat) (pos : 0 < k) :
    (faces (N (Long.test k))).length = 1664*k+2408 ∧
    (vertices (N (Long.test k))).length = 3328*k+4812 := by
  obtain ⟨f,v,_⟩ := register_size (Long.test k)
  have h := Long.variable_count k pos
  omega

def turns {n : Nat} (i : Fin n) (x y : Pose n) := if x i = y i then 0 else 1

theorem one_turn {n : Nat} (i j : Fin n) (x : Pose n) :
    turns i x (toggle x j) = if i = j then 1 else 0 := by
  by_cases e : i = j <;> simp [e,turns,toggle]

abbrev Conditions (t : Test m A) [DecidableEq A]
    (legal : Pose (N t + 16) → Fin (N t + 16) → Prop) (side : Pose (N t + 16) → Prop) :=
  Trace.Rules (Motion.Arc legal) (view t) side
    (Logic.Entry t) (Logic.Exit t) (Logic.Ordinary t) Logic.Change

theorem extract {t : Test m A} [DecidableEq A] (bounds : Logic.Bounds t)
    {legal : Pose (N t + 16) → Fin (N t + 16) → Prop} {side : Pose (N t + 16) → Prop}
    (g : Conditions t legal side) {n : Nat}
    (p : Count (Motion.Arc legal) (turns (coord t .z)) (folded _) (flat _) n) :
    ∃ d, Logic.FeasibleCount t d ∧ d ≤ n := by
  have h : Count (Motion.Arc legal) (Trace.meter (view t) Logic.toll) (folded _) (flat _) n := p
  obtain ⟨b,c,d,start,w,stop,le⟩ :=
    Trace.extract_count g Logic.entry_ordinary (Logic.disjoint bounds)
      (fun _ => rfl) (fun _ => rfl) h
  exact ⟨d,⟨b,c,start,w,stop⟩,le⟩

theorem lower (k : Nat)
    {legal : Pose (N (Long.test k) + 16) → Fin (N (Long.test k) + 16) → Prop}
    {side : Pose (N (Long.test k) + 16) → Prop}
    (g : Conditions (Long.test k) legal side) {n : Nat}
    (p : Count (Motion.Arc legal) (turns (coord (Long.test k) .z)) (folded _) (flat _) n) :
    2^k+1 ≤ n := by
  obtain ⟨d,h,le⟩ := extract (Long.graph k).bounds g p
  exact Nat.le_trans (Long.lower h) le

def opening {n : Nat} (i : Fin n) (x y : Pose n) := if !x i && y i then 1 else 0
def closing {n : Nat} (i : Fin n) (x y : Pose n) := if x i && !y i then 1 else 0

theorem directions {n : Nat} (i : Fin n) {R : Pose n → Pose n → Prop}
    {x y : Pose n} {u : Nat} (p : Count R (opening i) x y u) :
    ∃ d, Count R (closing i) x y d ∧ Count R (turns i) x y (u+d) ∧
      (x i).toNat + u = (y i).toNat + d := by
  induction p with
  | stay => exact ⟨_,.stay _,.stay _,rfl⟩
  | @step a b c k e _ ih =>
    obtain ⟨d,q,r,h⟩ := ih
    refine ⟨_,.step e q,?_,?_⟩
    · have gap : turns i a b = opening i a b + closing i a b := by
        cases p : a i <;> cases v : b i <;> simp [turns,opening,closing,p,v]
      rw [show opening i a b + k + (closing i a b + d) = turns i a b + (k+d) by omega]
      exact .step e r
    · cases p : a i <;> cases v : b i <;> simp [opening,closing,p,v] at h ⊢ <;> omega

theorem many_each (k : Nat)
    {legal : Pose (N (Long.test (k+1)) + 16) → Fin (N (Long.test (k+1)) + 16) → Prop}
    {side : Pose (N (Long.test (k+1)) + 16) → Prop}
    (g : Conditions (Long.test (k+1)) legal side) {u : Nat}
    (p : Count (Motion.Arc legal) (opening (coord (Long.test (k+1)) .z))
      (folded _) (flat _) u) :
    2^k+1 ≤ u ∧ ∃ d, Count (Motion.Arc legal) (closing (coord (Long.test (k+1)) .z))
      (folded _) (flat _) d ∧ d+1 = u ∧ 2^k ≤ d := by
  obtain ⟨d,q,r,h⟩ := directions _ p
  have l := lower _ g r
  rw [Nat.pow_succ] at l
  simp [folded,flat] at h
  exact ⟨by omega,d,q,by omega,by omega⟩

end Bloom.Pattern

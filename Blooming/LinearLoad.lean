import Blooming.LinearSetup

namespace Bloom.Compact.Linear.Physical
open Logic Pattern Route
open Bloom.Trace (Flag Settings)
open Target (fee)
variable {m : Nat} {A : Type} [DecidableEq A] (t : Test m A)

theorem fixed (s : Settings) (x y : State m A) :
    distance (Route.set t s x) (Route.set t s y) = diff (slots t) (value x) (value y) := by
  let fs := pre ++ arrive ++ depart ++ post
  have ord : (List.finRange (N t+16)).Perm (fs.map (flag t) ++ (slots t).map (coord t)) := by
    apply List.Subperm.perm_of_length_le
    · refine List.subperm_of_subset (List.nodup_finRange _) ?_
      intro i _
      rcases cover t i with ⟨h,rfl⟩|⟨u,rfl⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨h,by cases h <;> decide,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨u,slots_all t u,rfl⟩)
    simp [show fs.length = 16 by rfl,slots_length,Nat.add_comm]
  have eq : distance (Route.set t s x) (Route.set t s y) =
      diff (fs.map (flag t) ++ (slots t).map (coord t)) (Route.set t s x) (Route.set t s y) :=
    (ord.map (fun i => if Route.set t s x i = Route.set t s y i then 0 else (1:Nat))).sum_eq
  have same (u : Slot m A) (a b : Bool) : Pattern.physical u a = Pattern.physical u b ↔ a = b :=
    ⟨fun h => by simpa using congrArg (Pattern.physical u) h,congrArg _⟩
  rw [eq,diff_append,diff_map,diff_map]
  simp only [Route.set,write_flag,diff_self,Nat.zero_add,write_bit]
  simp [diff,same]

theorem half (x : Word m) (u : Bool) :
    diff (pairs m) (fun _ => u) (encode x) = m := by
  suffices ∀ l : List (Fin m), diff (l.flatMap fun j => [(j,true),(j,false)])
      (fun _ => u) (encode x) = l.length from (this (List.finRange m)).trans List.length_finRange
  intro l
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,diff_cons,ih,List.length_cons]
    cases v : x j <;> cases u <;> simp [encode,v,Nat.add_comm]

theorem load_cost (x : Word m) (w : A → Bool) :
    before t (put false x x w) = 2*m + diff t.as (fun _ => true) w := by
  rw [before,fixed,slots]
  simp only [diff_append,diff_map,diff_cons]
  change diff (pairs m) (fun _ => true) (encode x) + 0 + diff t.as (fun _ => true) w +
      diff (pairs m) (fun _ => true) (encode x) = _
  rw [half]
  omega

theorem unload_cost (x : Word m) (w : A → Bool) :
    after t (put true x x w) = 2*m + diff t.as (fun _ => false) w := by
  rw [after,fixed,symm,slots]
  simp only [diff_append,diff_map,diff_cons]
  change diff (pairs m) (fun _ => false) (encode x) + 0 + diff t.as (fun _ => false) w +
      diff (pairs m) (fun _ => false) (encode x) = _
  rw [half]
  omega

end Bloom.Compact.Linear.Physical

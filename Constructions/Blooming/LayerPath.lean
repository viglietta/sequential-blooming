import Blooming.LayerAxis
import Blooming.JobDataClimb

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → Job} {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

abbrev itinerary (a : Job) (b : Face a.n) := a.d.packet.tree.path b

structure Access (w : X → Word) (j : X → Job) (g : ∀ x, Face (j x).n) : Prop where
  job : Fast w (fun x => (j x).word)
  size : Len w (fun x => (itinerary (j x) (g x)).length)
  atIndex : ∀ {Y : Type} {v : Y → Word} (e : Y → X), Fast v (fun y => w (e y)) →
    ∀ i : ∀ y, Fin (itinerary (j (e y)) (g (e y))).length, Idx v i →
      Idx v (fun y => (itinerary (j (e y)) (g (e y))).get (i y))

theorem take_step {A : Type} (l : List A) (i : Fin l.length) :
    l.take (i.val+1) = l.take i.val ++ [l.get i] := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrArg (List.cons a) (ih i)

theorem pull_append {n} (r : Packet n) (s : Pose n) (k : Fin n) (l : List (Fin n))
    (i : Fin n) (a : Lift) :
    pull r s k (l ++ [i]) a = (pull r s k l a).move
      (pinCode r.data i) (axisCode r i) (back s k i) := by
  induction l generalizing a with
  | nil => rfl
  | cons j l ih => rw [List.cons_append,pull,pull,ih]

def along (j : Job) (g : Face j.n) (k : Nat) :=
  pull j.d.packet j.s j.i ((itinerary j g).take k) .start
def returning (j : Job) (g : Face j.n) (k : Nat) :=
  push j.d.packet j.s (((itinerary j g).reverse.take k).reverse)
    (localPoint j.d.packet j.s j.i g)

theorem along_succ (j : Job) (g : Face j.n) (k : Fin (itinerary j g).length) :
    let h := (itinerary j g).get k
    along j g (k.val+1) = (along j g k.val).move
      (pinCode j.d.packet.data h) (axisCode j.d.packet h) (back j.s j.i h) := by
  dsimp only [along]
  rw [take_step,pull_append]

theorem return_succ (j : Job) (g : Face j.n) (k : Fin (itinerary j g).length) :
    let h := (itinerary j g).get k.rev
    returning j g (k.val+1) = (returning j g k.val).move
      (pinCode j.d.packet.data h) (axisCode j.d.packet h) (rest j.s h) := by
  let l := itinerary j g
  let t : Fin l.reverse.length := ⟨k.val,by rw [List.length_reverse];exact k.isLt⟩
  have e : l.reverse.get t = l.get k.rev := by
    simp only [List.get_eq_getElem,List.getElem_reverse,t,Fin.val_rev,Nat.sub_sub,add_comm 1]
  have step : l.reverse.take (k.val+1) = l.reverse.take k.val ++ [l.get k.rev] :=
    (take_step l.reverse t).trans (by rw [e])
  dsimp only [returning]
  rw [step,List.reverse_append,List.reverse_singleton,List.singleton_append,push]

theorem Access.pull (h : Access w j g) :
    LiftOK w blank (fun x => localPoint (j x).d.packet (j x).s (j x).i (g x)) := by
  let u x := (itinerary (j x) (g x)).length
  have b : LiftOK w blank (fun x => along (j x) (g x) 0) := LiftOK.start
  have s := chain (fun x => along (j x) (g x)) h.size b
  have c : LiftOK w blank (fun x => along (j x) (g x) (u x)) := by
    apply s
    simp only [along_succ]
    have a := h.job.lift u
    have i := h.atIndex Sigma.fst (outer w u) Sigma.snd (idx w u)
    exact (reg_lift _).move (pinOK a i) (axisOK a i) (backOK a i)
  simpa only [along,u,List.take_length,localPoint,itinerary] using c

theorem Access.push (h : Access w j g) :
    LiftOK w blank (fun x => earlier (j x).d.packet (j x).s (j x).i (g x)) := by
  let u x := (itinerary (j x) (g x)).length
  have b : LiftOK w blank (fun x => returning (j x) (g x) 0) := h.pull
  have s := chain (fun x => returning (j x) (g x)) h.size b
  have c : LiftOK w blank (fun x => returning (j x) (g x) (u x)) := by
    apply s
    simp only [return_succ]
    have a := h.job.lift u
    have rev : Idx (more w u) (fun z => z.2.rev) := by
      apply Fast.change (Job.minus (h.size.lift u) ((idx w u).add (Len.const 1)))
      intro z
      simp [Fin.val_rev,u]
    have i := h.atIndex Sigma.fst (outer w u) (fun z => z.2.rev) rev
    exact (reg_lift _).move (pinOK a i) (axisOK a i) (restOK a i)
  have eq (x : X) : returning (j x) (g x) (u x) =
      earlier (j x).d.packet (j x).s (j x).i (g x) := by
    rw [returning,List.take_of_length_le (by simp [u]),List.reverse_reverse]
    rfl
  simp only [eq] at c
  exact c

end
end Bloom.Search.RealSpace.Radical.Layer

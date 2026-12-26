import Blooming.JobDataClimb
import Blooming.JobData

namespace Bloom.Search.Binary.Turn.Job
open Gen Complexity Bridge ConvexUnfolding RealSpace.Radical.Uniform
open SectionI.Reg (rep ratWord)
open SectionE.RegisteredPairMaps
variable {X : Type} {w : X → Word} {j : X → Job}
    {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

private def atDepth (u : Job) (z : Face u.n) (m : Nat) :=
  if (up u)^[m] z = 0 then ([] : Word) else [true]

private theorem depth_ok (u : Job) (k : Nat) (z : Face u.n)
    (e : (u.d.packet.tree.path z).length ≤ k) :
    ((List.finRange k).flatMap fun i => atDepth u z i.val) =
      rep (u.d.packet.tree.path z).length := by
  induction k generalizing z with
  | zero =>
    rw [Nat.eq_zero_of_le_zero e]
    rfl
  | succ k ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    have step (i : Fin k) : atDepth u z i.succ.val = atDepth u (up u z) i.val := by
      rw [atDepth,atDepth,Fin.val_succ,Function.iterate_succ_apply]
    simp only [step]
    cases z using Fin.cases with
    | zero =>
      rw [show up u 0 = 0 from rfl,ih 0 (by simp [u.d.packet.tree.root])]
      rfl
    | succ i =>
      rw [u.d.packet.tree.step,List.length_append,List.length_singleton] at e ⊢
      rw [show up u i.succ = u.d.packet.tree.parent i from rfl,ih _ (by omega)]
      simp [atDepth,rep,List.replicate_succ]

private theorem at_ok (u : Job) (z : Face u.n) (i k : Nat)
    (e : i+k+1 = (u.d.packet.tree.path z).length) :
    ((up u)^[k] z).val-1 = ((u.d.packet.tree.path z)[i]'(by omega)).val := by
  induction k generalizing z with
  | zero =>
    cases z using Fin.cases with
    | zero => simp [u.d.packet.tree.root] at e
    | succ j =>
      rw [u.d.packet.tree.step,List.length_append,List.length_singleton] at e
      have h : i = (u.d.packet.tree.path (u.d.packet.tree.parent j)).length := by omega
      simp [u.d.packet.tree.step,h]
  | succ k ih =>
    cases z using Fin.cases with
    | zero => simp [u.d.packet.tree.root] at e
    | succ j =>
      rw [u.d.packet.tree.step,List.length_append,List.length_singleton] at e
      rw [Function.iterate_succ_apply,show up u j.succ = u.d.packet.tree.parent j from rfl]
      have a := ih (u.d.packet.tree.parent j) (by omega)
      simpa only [u.d.packet.tree.step,List.getElem_append_left (show
        i < (u.d.packet.tree.path (u.d.packet.tree.parent j)).length by omega)] using a

theorem pathSize (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Len w (fun x => ((j x).d.packet.tree.path (g x)).length) := by
  let n x := (j x).n
  have h := ancestor (j:=fun p : Mark n => j p.1) (g:=fun p => g p.1)
    (hj.lift n) (hg.lift n) (idx w n)
  apply Fast.change (loop (size hj) ((Fast.eq h (Len.const 0)).branch
    (Fast.const []) (Fast.const [true])))
  intro x
  have eq (u : Job) (z : Face u.n) (m : Nat) :
      (if decide (rep ((up u)^[m] z).val = rep 0) then [] else [true]) = atDepth u z m := by
    have e (a : Face u.n) : rep a.val = rep 0 ↔ a = 0 := by
      constructor
      · intro he
        exact Fin.ext (by simpa [rep] using congrArg List.length he)
      · rintro rfl; rfl
    simp only [atDepth,decide_eq_true_eq,e]
  simp only [eq]
  exact depth_ok (j x) (j x).n (g x) (by
    simpa using ((j x).d.packet.tree.once (g x)).length_le_card)

theorem pathAt {i : ∀ x, Fin (((j x).d.packet.tree.path (g x)).length)}
    (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) (hi : Idx w i) :
    Idx w (fun x => ((j x).d.packet.tree.path (g x)).get (i x)) := by
  have h := ancestor hj hg (minus (pathSize hj hg) (hi.add (Len.const 1)))
  apply Fast.change (minus h (Len.const 1))
  intro x
  exact congrArg rep (at_ok (j x) (g x) (i x).val
    (((j x).d.packet.tree.path (g x)).length - ((i x).val+1)) (by have := (i x).isLt; omega))

theorem path (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Fast w (fun x => SectionF.RegisteredListFold.encodeList
      (((j x).d.packet.tree.path (g x)).map fun i => rep i.val)) := by
  let n x := ((j x).d.packet.tree.path (g x)).length
  have h := pathAt (j:=fun p : Mark n => j p.1) (g:=fun p => g p.1) (i:=fun p => p.2)
    (hj.lift n) (hg.lift n) (idx w n)
  apply Fast.change (Compact.Emit.run (pathSize hj hg) h)
  intro x
  have e (u : Job) (z : Face u.n) : (List.finRange (u.d.packet.tree.path z).length).map
      (fun i => rep ((u.d.packet.tree.path z).get i).val) =
      (u.d.packet.tree.path z).map fun i => rep i.val := by
    apply List.ext_getElem <;> simp
  exact congrArg SectionF.RegisteredListFold.encodeList (e (j x) (g x))

end Bloom.Search.Binary.Turn.Job

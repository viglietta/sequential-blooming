import Blooming.LayerLevel

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

variable {n : X → Nat}

theorem descend_bound (a : Head n I) (r : Reply I) (h : r.addr.length ≤ a.p.length) :
    (tape w (descend a r)).length ≤ (tape w a).length + 2*Fintype.card I := by
  unfold descend
  cases r.reg
  · exact Nat.le_add_right _ _
  next i =>
    simp only [tape,pairWords_length,rep,List.length_replicate,route_size]
    have := mark_length i
    omega

def Answer (f : X → Nat → I → K) (a : Head n I) :=
  token (point (f a.x a.use a.i) a.p)

def Stable (a : Head n I) (f : X → Nat → I → K) (r : Reply I) :=
  r.addr.length ≤ a.p.length ∧ r.eval (f a.x (a.use - 1)) = Answer f a ∧
    (a.use = 0 → r.reg = none)

omit [Fintype I] in
theorem reads {g : Head n I → Reply I} {f : X → Nat → I → K}
    (ok : ∀ a, Stable a f (g a)) (a : Head n I) (k : Nat) (h : a.use ≤ k) :
    (g ((fun u => descend u (g u))^[k] a)).out = Answer f a := by
  induction k generalizing a with
  | zero =>
    have v := (ok a).2.1
    rw [Reply.eval,(ok a).2.2 (by omega)] at v
    exact v
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have v := (ok a).2.1
    rw [Reply.eval] at v
    cases t : (g a).reg
    · have fix : descend a (g a) = a := by simp [descend,t]
      rw [fix,Function.iterate_fixed (f:=fun u => descend u (g u)) fix]
      rw [t] at v
      exact v
    next i =>
      rw [t] at v
      rw [descend,t]
      exact (ih _ (by dsimp;omega)).trans v

theorem iterate (f : X → Nat → I → K) (h : Len w n)
    (base : ∀ i, Local w (fun x => f x 0 i))
    (step : ∀ i, Read (more w n) (fun y => f y.1 y.2.val)
      (fun y => f y.1 (y.2.val+1) i)) (i : I) :
    Local w (fun x => f x (n x) i) := by
  choose r u q using step
  have fast := quick_inspect base u
  let g := inspect f r
  have ok : ∀ a, Stable a f (g a) := by
    rintro ⟨x,k,b,j,p⟩
    cases k with
    | zero => exact ⟨Nat.zero_le _,rfl,fun _ => rfl⟩
    | succ k =>
      have a := q j ⟨x,⟨k,b⟩⟩ p
      exact ⟨a.1,a.2,fun e => False.elim (Nat.succ_ne_zero k e)⟩
  let initial : X × List Port → Head n I := fun a => ⟨a.1,n a.1,le_rfl,i,a.2⟩
  have s := Fast.self (key w)
  have len := h.via Prod.fst (first s)
  have init : Fast (key w) (fun a => tape w (initial a)) :=
    ((first s).pair len).pair ((Fast.const (mark i)).pair (second s))
  have z := iterateFast (start:=initial) (step:=fun a => descend a (g a))
    (descend_time fast) _ (fun a => descend_bound a _ (ok a).1) init len
  apply Fast.change (fast.out.via (fun a => (fun b => descend b (g b))^[n a.1] (initial a)) z)
  intro a
  exact reads ok _ _ le_rfl

end
end Bloom.Search.RealSpace.Radical.Layer

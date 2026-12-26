import EndAccess
import FlatNet
import Blooming.LayerCells
import Blooming.BitMachineBoolean

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → EndJob} {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

theorem same {n : X → Nat} {u v : ∀ x, Fin (n x)} (a : Idx w u) (b : Idx w v) :
    Bit w (fun x => decide (u x = v x)) := a.eq b

theorem pinOK (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    DirOK w (fun x => pinCode (j x).d.packet.data (f x)) :=
  ⟨.rat (EndJob.pin hj hf 0),.rat (EndJob.pin hj hf 1),.rat (EndJob.pin hj hf 2)⟩

theorem normalOK (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    DirOK w (fun x => normalCode (j x).d.packet.data (g x)) :=
  ⟨.rat (EndJob.normal hj hg 0),.rat (EndJob.normal hj hg 1),.rat (EndJob.normal hj hg 2)⟩

theorem unitOK (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    DirOK w (fun x => unitCode (j x).d.packet.data (g x)) :=
  DirOK.scale (Local.root (EndJob.normSq hj hg)).inv (normalOK hj hg)

theorem axisOK (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    DirOK w (fun x => axisCode (j x).d.packet (f x)) :=
  (unitOK (g:=fun x => (f x).succ) hj (hf.add (Len.const 1))).axis
    (unitOK (g:=fun x => (j x).d.packet.tree.parent (f x)) hj (EndJob.parent hj hf))

variable {r : X → I → K}

theorem restOK (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    Poly w r (fun x => rest (j x).s (f x)) :=
  Poly.select (EndJob.bit hj hf) (.fixed 1) (.fixed 0)

theorem backOK (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    Poly w r (fun x => back (j x).s (j x).i (f x)) := by
  have hi : Idx w (fun x => (j x).i) := EndJob.index hj
  have t := Poly.select (EndJob.bit hj hi) ((Poly.fixed (f:=r) 1).minus Poly.T) Poly.T
  have u := (Poly.fixed 0).minus (Poly.select (same hf hi) t (restOK hj hf))
  simpa only [decide_eq_true_eq,back,P.z,P.o] using u

theorem gapOK {a : X → Lift} (hj : Fast w (fun x => (j x).word))
    (h : LiftOK w r a) (hg : Idx w g) :
    Aff w r (fun x => gap (j x).d.packet (a x) (g x)) :=
  (Aff.of (h.den.times (.lit (.rat (EndJob.offset hj hg))))).minus (h.num.dot (normalOK hj hg))

theorem deltaOK {a b : X → Lift} (h : LiftOK w r a) (k : LiftOK w r b) :
    Vec w r (fun x => delta (a x) (b x)) :=
  (h.num.times k.den).minus (k.num.times h.den)

end
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → EndJob} {f : ∀ x, Fin (j x).n} {g : ∀ x, Face (j x).n}

abbrev itinerary (a : EndJob) (b : Face a.n) := a.d.packet.tree.path b

structure Access (w : X → Word) (j : X → EndJob) (g : ∀ x, Face (j x).n) : Prop where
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

def along (j : EndJob) (g : Face j.n) (k : Nat) :=
  pull j.d.packet j.s j.i ((itinerary j g).take k) .start
def returning (j : EndJob) (g : Face j.n) (k : Nat) :=
  push j.d.packet j.s (((itinerary j g).reverse.take k).reverse)
    (localPoint j.d.packet j.s j.i g)

theorem along_succ (j : EndJob) (g : Face j.n) (k : Fin (itinerary j g).length) :
    let h := (itinerary j g).get k
    along j g (k.val+1) = (along j g k.val).move
      (pinCode j.d.packet.data h) (axisCode j.d.packet h) (back j.s j.i h) := by
  dsimp only [along]
  rw [take_step,pull_append]

theorem return_succ (j : EndJob) (g : Face j.n) (k : Fin (itinerary j g).length) :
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
      apply Fast.change (EndJob.minus (h.size.lift u) ((idx w u).add (Len.const 1)))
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
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

open Binary.Turn
variable {m n : X → Nat}

theorem leBit (a : Len w m) (b : Len w n) : Bit w (fun x => decide (m x ≤ n x)) := by
  apply Fast.change (Fast.eq (EndJob.minus a b) (Len.const 0))
  intro x
  simp [rep,Nat.sub_eq_zero_iff_le]

theorem ltBit (a : Len w m) (b : Len w n) : Bit w (fun x => decide (m x < n x)) :=
  leBit (a.add (Len.const 1)) b

theorem repRange {m n : Nat} (h : m ≤ n) :
    ((List.finRange n).flatMap fun i => if i.val < m then [true] else []) = rep m := by
  induction n generalizing m with
  | zero => simp [show m = 0 by omega,rep]
  | succ n ih =>
    cases m with
    | zero => simp [rep]
    | succ m =>
      rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
      simp only [Fin.val_zero,Fin.val_succ,Nat.zero_lt_succ,ite_true,
        Nat.succ_lt_succ_iff,List.singleton_append,ih (by omega : m ≤ n)]
      exact (List.replicate_succ ..).symm

theorem quotient (a : Len w m) (b : Len w n) : Len w (fun x => m x / n x) := by
  have c := (idx w m).add (Len.const 1)
  have p := leBit (c.mul (b.lift m)) (a.lift m)
  have t := ltBit (Len.const 0) b
  have div := loop a (p.branch (Fast.const [true]) (Fast.const []))
  apply Fast.change (t.branch div (Fast.const []))
  intro x
  simp only [decide_eq_true_eq]
  split
  next h =>
    have d := repRange (Nat.div_le_self (m x) (n x))
    simpa only [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le h] using d
  next h => simp [show n x = 0 by omega,rep]

theorem remainder (a : Len w m) (b : Len w n) : Len w (fun x => m x % n x) := by
  apply Fast.change (EndJob.minus a (b.mul (quotient a b)))
  intro x
  simp only [Nat.mod_eq_sub_mul_div]

theorem chooseBit {t u v : X → Bool} (h : Bit w t) (a : Bit w u) (b : Bit w v) :
    Bit w (fun x => if t x then u x else v x) :=
  (h.branch a b).change (fun _ => by dsimp only; split <;> rfl)

theorem chooseLen {t : X → Bool} (h : Bit w t) (a : Len w m) (b : Len w n) :
    Len w (fun x => if t x then m x else n x) :=
  (h.branch a b).change (fun _ => by dsimp only; split <;> rfl)

theorem chooseAff {t : X → Bool} {a b : X → Form} (h : Bit w t)
    (u : Aff w blank a) (v : Aff w blank b) :
    Aff w blank (fun x => if t x then a x else b x) := by
  constructor
  · simpa only [apply_ite] using Poly.select h u.a₁ v.a₁
  · simpa only [apply_ite] using Poly.select h u.a₂ v.a₂
  · simpa only [apply_ite] using Poly.select h u.a₃ v.a₃
  · simpa only [apply_ite] using Poly.select h u.a₄ v.a₄
end
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

open Binary.Turn
abbrev Gate := Check × P
def atG (xs : List Gate) (i : Nat) := xs[i]?.getD (.zero,P.z)

structure Gates (w : X → Word) (g : X → List Gate) : Prop where
  len : Len w (fun x => (g x).length)
  kind : ∀ {i : X → Nat}, Len w i → Fast w (fun x => checkCode (atG (g x) (i x)).1)
  poly : ∀ {i : X → Nat}, Len w i → Poly w blank (fun x => (atG (g x) (i x)).2)

variable {a b : X → List Gate} {p : X → P}

theorem Gates.nil : Gates w (fun _ => []) :=
  ⟨Len.const 0,fun _ => Fast.const [],fun _ => .fixed 0⟩

theorem consAt (k : Gate) (l : List Gate) (i : Nat) :
    atG (k :: l) i = if 0 < i then atG l (i-1) else k := by
  cases i <;> simp [atG]

theorem appendAt {A : Type} (a b : List A) (i : Nat) (v : A) :
    (a ++ b)[i]?.getD v = if i < a.length then a[i]?.getD v else b[i-a.length]?.getD v := by
  split
  next h => rw [List.getElem?_append_left h]
  next h => rw [List.getElem?_append_right (by omega)]

theorem Gates.cons (k : Check) (b : Poly w blank p) (h : Gates w a) :
    Gates w (fun x => (k,p x)::a x) := by
  refine ⟨h.len.add (Len.const 1),?_,?_⟩
  · intro i e
    apply Fast.change ((ltBit (Len.const 0) e).branch (h.kind (EndJob.minus e (Len.const 1)))
      (Fast.const (checkCode k)))
    intro x
    simp only [consAt,decide_eq_true_eq]
    split <;> rfl
  intro i e
  simpa only [consAt,apply_ite,decide_eq_true_eq] using
    Poly.select (ltBit (Len.const 0) e) (h.poly (EndJob.minus e (Len.const 1))) b

theorem Gates.append (u : Gates w a) (v : Gates w b) :
    Gates w (fun x => a x ++ b x) := by
  refine ⟨(u.len.add v.len).change (fun _ => by simp),?_,?_⟩
  · intro i e
    apply Fast.change ((ltBit e u.len).branch (u.kind e) (v.kind (EndJob.minus e u.len)))
    intro x
    simp only [atG,appendAt,decide_eq_true_eq]
    split <;> rfl
  intro i e
  simpa only [atG,appendAt,apply_ite,decide_eq_true_eq] using
    Poly.select (ltBit e u.len) (u.poly e) (v.poly (EndJob.minus e u.len))

theorem Gates.select {t : X → Bool} (h : Bit w t) (u : Gates w a) (v : Gates w b) :
    Gates w (fun x => if t x then a x else b x) := by
  constructor
  · simpa only [apply_ite] using chooseLen h u.len v.len
  · intro i e
    apply Fast.change (h.branch (u.kind e) (v.kind e))
    intro x
    split <;> rfl
  intro i e
  have q (x : X) : (atG (if t x then a x else b x) (i x)).2 =
      if t x then (atG (a x) (i x)).2 else (atG (b x) (i x)).2 := by split <;> rfl
  simp only [q]
  exact Poly.select h (u.poly e) (v.poly e)

end
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

structure Line (w : X → Word) (r : X → Row) : Prop where
  gates : Gates w (fun x => (r x).gate)
  strict : Bit w (fun x => (r x).strict)
  form : Aff w blank (fun x => (r x).form)

variable {a b : X → Row}

theorem Line.plainOK {p : X → Bool} {f : X → Form} (u : Bit w p) (h : Aff w blank f) :
    Line w (fun x => plain (p x) (f x)) := ⟨.nil,u,h⟩

theorem Line.vanish (h : Line w a) : Line w (fun x => (a x).vanish) :=
  ⟨.cons .zero h.form.a₁ h.gates,h.strict,h.form.drop⟩

theorem Line.combine (h : Line w a) (k : Line w b) :
    Line w (fun x => (a x).combine (b x)) := by
  have q : Bit w (fun x => (a x).strict || (b x).strict) := by
    apply Fast.change (chooseBit h.strict (Bit.const true) k.strict)
    intro x
    simp
  exact ⟨.cons .pos h.form.a₁ (.cons .neg k.form.a₁ (h.gates.append k.gates)),q,
    (k.form.drop.times h.form.a₁).minus (h.form.drop.times k.form.a₁)⟩

theorem Line.select {t : X → Bool} (e : Bit w t) (h : Line w a) (k : Line w b) :
    Line w (fun x => if t x then a x else b x) := by
  constructor
  · simpa only [apply_ite] using Gates.select e h.gates k.gates
  · simpa only [apply_ite] using chooseBit e h.strict k.strict
  · simpa only [apply_ite] using chooseAff e h.form k.form

structure TableOK (w : X → Word) (s : X → List Row) : Prop where
  len : Len w (fun x => (s x).length)
  get : ∀ {i : X → Nat}, Len w i → ∃ a, Line w a ∧ ∀ x (h : i x < (s x).length),
      a x = (s x)[i x]

variable {s t : X → List Row}

theorem TableOK.nil : TableOK w (fun _ => []) :=
  ⟨Len.const 0,fun _ => ⟨_,Line.plainOK (Bit.const false) (Aff.of (.fixed 0)),fun _ h => by simp at h⟩⟩

theorem TableOK.one (h : Line w a) : TableOK w (fun x => [a x]) := by
  refine ⟨Len.const 1,?_⟩
  intro i _
  refine ⟨a,h,?_⟩
  intro x hx
  simp at hx
  simp [hx]

theorem TableOK.append (u : TableOK w s) (v : TableOK w t) :
    TableOK w (fun x => s x ++ t x) := by
  refine ⟨(u.len.add v.len).change (fun _ => by simp),?_⟩
  intro i e
  obtain ⟨a,p,ha⟩ := u.get e
  obtain ⟨b,q,hb⟩ := v.get (Binary.Turn.EndJob.minus e u.len)
  refine ⟨_, Line.select (ltBit e u.len) p q,?_⟩
  intro x hx
  rw [List.length_append] at hx
  simp only [decide_eq_true_eq]
  split
  next h => rw [List.getElem_append_left h,ha x h]
  next h => rw [List.getElem_append_right (by omega),hb x (by omega)]

end
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

def pairs (s t : List Row) := s.flatMap (fun a => t.map (Row.combine a))

theorem length_pairs (s t : List Row) : (pairs s t).length = s.length * t.length := by
  induction s with
  | nil => simp [pairs]
  | cons a s ih =>
    rw [show pairs (a::s) t = t.map (Row.combine a) ++ pairs s t by rfl,List.length_append,
      List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pair_entry (s t : List Row) (i j : Nat) (p : i < s.length) (q : j < t.length) :
    (pairs s t)[t.length*i + j]? = some (s[i].combine t[j]) := by
  induction s generalizing i with
  | nil => simp at p
  | cons a s ih =>
    rw [show pairs (a::s) t = t.map (Row.combine a) ++ pairs s t by rfl]
    cases i with
    | zero =>
      rw [Nat.mul_zero,zero_add,List.getElem?_append_left (by simpa using q),
        List.getElem?_eq_getElem (by simpa using q),List.getElem_map,List.getElem_cons_zero]
    | succ i =>
      rw [Nat.mul_succ,List.getElem?_append_right (by rw [List.length_map];omega),
        List.length_map,show t.length*i+t.length+j-t.length = t.length*i+j by omega,
        ih i (by simpa using p)]
      rfl

variable {s : X → List Row}

theorem TableOK.pair (h : TableOK w s) : TableOK w (fun x => pairs (s x) (s x)) := by
  refine ⟨(h.len.mul h.len).change (fun _ => by simp only [length_pairs]),?_⟩
  intro i e
  obtain ⟨a,p,ha⟩ := h.get (quotient e h.len)
  obtain ⟨b,q,hb⟩ := h.get (remainder e h.len)
  refine ⟨_,p.combine q,?_⟩
  intro x hx
  have bound : i x < (s x).length * (s x).length := by rwa [length_pairs] at hx
  have pos : 0 < (s x).length := Nat.pos_of_ne_zero fun z => by simp [z] at bound
  have lo := (Nat.div_lt_iff_lt_mul pos).mpr bound
  have hi := Nat.mod_lt (i x) pos
  have eq := pair_entry (s x) (s x) _ _ lo hi
  rw [Nat.div_add_mod,List.getElem?_eq_getElem hx] at eq
  rw [ha x lo,hb x hi]
  exact (Option.some.inj eq).symm

theorem TableOK.projected (h : TableOK w s) : TableOK w (fun x => (s x).map Row.vanish) := by
  refine ⟨h.len.change (fun _ => by simp),?_⟩
  intro i e
  obtain ⟨a,p,ha⟩ := h.get e
  refine ⟨_,p.vanish,?_⟩
  intro x hx
  rw [List.getElem_map,ha x (by simpa using hx)]

theorem TableOK.elim (h : TableOK w s) : TableOK w (fun x => eliminate (s x)) :=
  h.projected.append h.pair

theorem TableOK.reduce (h : TableOK w s) : TableOK w (fun x => RealSpace.reduce (s x)) :=
  h.elim.elim.elim

end
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → EndJob} {f g : ∀ x, Face (j x).n} {m : Mode}

theorem readPathOK (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Access w j g :=
  ⟨hj,EndJob.pathSize hj hg,fun e p _ hi => EndJob.pathAt (hj.via e p) (hg.via e p) hi⟩

theorem touchBit (m : Mode) (a : Idx w f) (b : Idx w g) :
    Bit w (fun x => decide (m = .weak ∧ f x ≠ g x)) := by
  cases m
  · simpa using (Bit.const (w:=w) false)
  · apply Fast.change (chooseBit (same a b) (Bit.const false) (Bit.const true))
    intro x
    by_cases e : f x = g x <;> simp [e]

def side (j : EndJob) (m : Mode) (f : Face j.n) :=
  surface j.d.packet m f (localPoint j.d.packet j.s j.i f)

theorem panel (m : Mode) (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) :
    TableOK w (fun x => side (j x) m (f x)) := by
  have p := (readPathOK hj hf).pull
  have a := Line.plainOK (Bit.const false) ((Aff.of (Poly.fixed 0)).minus (gapOK hj p hf))
  unfold side surface
  apply TableOK.append (TableOK.one a)
  have n := (EndJob.size hj).add (Len.const 1)
  refine ⟨n.change (fun _ => by simp),?_⟩
  intro k hk
  let g (x : X) : Face (j x).n := ⟨k x % ((j x).n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hg : Idx w g := remainder hk n
  refine ⟨_,Line.plainOK (touchBit m hg hf) (gapOK hj p hg),?_⟩
  intro x hx
  simp only [List.length_map,List.length_finRange] at hx
  rw [List.getElem_map,List.getElem_finRange]
  have e : g x = ⟨k x,hx⟩ := Fin.ext (Nat.mod_eq_of_lt hx)
  rw [e]
  rfl

end
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → EndJob} {f g : ∀ x, Face (j x).n} {m : Mode}

theorem bounded {n : X → Nat} {p : Mark n → Prop} (h : Len w n)
    (u : Can (more w n) p) : Can w (fun x => ∃ i, p ⟨x,i⟩) :=
  Can.any (tag:=fun _ i => rep i.val) (Compact.Emit.run h (idx w n)) u

theorem enabled {p q : X → Prop} (a : Can w p)
    (b : Can (fun x : {t // p t} => w x.val) (fun x => q x.val))
    (e : ∀ x, q x → p x) : Can w q := by
  obtain ⟨L,l,z⟩ := b
  have s : Can w (fun x => L (w x)) := ⟨L,l,fun _ => Iff.rfl⟩
  refine (a.and s).change (fun x => ⟨fun h => ?_,fun h => ?_⟩)
  · exact (z ⟨x,h.1⟩).mp h.2
  exact ⟨e x h,(z ⟨x,e x h⟩).mpr h⟩

theorem belongs (hj : Fast w (fun x => (j x).word)) (hg : Idx w g) :
    Can w (fun x => (j x).i ∈ itinerary (j x) (g x)) := by
  let n x := (itinerary (j x) (g x)).length
  have positions := EndJob.pathAt (j:=fun p : Mark n => j p.1) (g:=fun p => g p.1)
    (i:=fun p => p.2) (hj.lift n) (hg.lift n) (idx w n)
  have matchBit := same positions (EndJob.index (hj.lift n))
  apply (bounded (EndJob.pathSize hj hg) (Can.bit matchBit)).change
  intro x
  simp only [decide_eq_true_eq]
  exact List.mem_iff_get.symm

theorem limited (hj : Fast w (fun x => (j x).word)) (hf : Idx w f) (hg : Idx w g) :
    Can w (fun x => cost (j x).d.packet (j x).i (f x) +
      cost (j x).d.packet (j x).i (g x) ≤ 2) := by
  apply ((belongs hj hf).and (belongs hj hg)).not.change
  intro x
  by_cases a : (j x).i ∈ (j x).d.packet.tree.path (f x) <;>
    by_cases b : (j x).i ∈ (j x).d.packet.tree.path (g x) <;>
    simp [cost,itinerary,a,b]

end
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → EndJob} {f g : ∀ x, Face (j x).n} {m : Mode}

def Sheets (w : X → Word) (s : X → List Row) :=
  ∀ {Y : Type} {v : Y → Word} (e : Y → X), Fast v (fun y => w (e y)) →
    TableOK v (fun y => s (e y))

def labels (q : X → List Test) : RowTag q := fun _ i => rep i.val

theorem rows_of_line {q : X → List Test} {tag : RowTag q}
    (gen : Fast w (fun x => SectionF.RegisteredListFold.encodeList
      ((List.finRange (q x).length).map (tag x))))
    (hj : Fast w (fun x => (j x).word))
    (mem : ∀ x, q x ∈ systems (j x).d.packet m (j x).s (j x).i)
    {r : Ref q → Row} (p : Line (rowWord w tag) r)
    (eq : ∀ x : Ref q, project (r x) = (q x.1).get x.2) :
    Rows w q tag (fun x => Budget.roots (j x).d.packet) := by
  have t : EndJob.Member (fun x : Ref q => j x.1) m (fun x => (q x.1).get x.2) :=
    fun x => ⟨_,mem x.1,List.get_mem ..⟩
  have a := hj.via Sigma.fst (first (Fast.self (rowWord w tag)))
  refine ⟨gen,EndJob.small t,EndJob.gates t,?_,?_,?_,?_,?_⟩
  · simp only [← eq]; exact p.strict
  · simp only [← eq]; exact p.gates.len
  · intro k _
    simp only [← eq]
    exact p.gates.kind (Len.const k)
  · intro i hi
    apply EndJob.value a t i hi
    simp only [← eq]
    exact p.form.a₄.localK i hi
  intro k _ i hi
  apply EndJob.gate a t k i hi
  simp only [← eq]
  exact (p.gates.poly (Len.const k)).localK i hi

theorem bundle {s : X → List Row} (hj : Fast w (fun x => (j x).word))
    (mem : ∀ x, s x ∈ raw (j x).d.packet m (j x).s (j x).i)
    (sheet : Sheets w s) :
    Rows w (fun x => block (s x)) (labels _) (fun x => Budget.roots (j x).d.packet) := by
  let q x := block (s x)
  let n x := (q x).length
  have size : Len w n :=
    (sheet id (Fast.self w)).reduce.len.change (fun _ => by simp [n,q,block])
  have lines := (sheet Sigma.fst (outer w n)).reduce
  obtain ⟨a,p,h⟩ := lines.get (idx w n)
  have src (x : X) : q x ∈ systems (j x).d.packet m (j x).s (j x).i :=
    List.mem_map.mpr ⟨_,mem x,rfl⟩
  apply rows_of_line (tag:=labels q) (Compact.Emit.run size (idx w n)) hj src p
  intro x
  have e := x.2.isLt
  simp only [q,block,List.length_map] at e
  rw [h x e]
  simp only [q,block,List.get_eq_getElem,List.getElem_map]

end
end Bloom.Search.RealSpace.Radical.EndpointLayer

namespace Bloom.Search.RealSpace.Radical.EndpointLayer
open Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}
open Binary.Turn
variable {j : X → EndJob} {f g : ∀ x, Face (j x).n} {m : Mode}

def joined (j : EndJob) (m : Mode) (f g : Face j.n) (z : List Row) :=
  side j m f ++ side j m g ++ z

def violates (s : List Row) := (FlatNet.endpoint (block s)).succeeds = true

def bad (j : EndJob) (m : Mode) (f g : Face j.n) :=
  ∃ z ∈ distinction j.d.packet m j.s j.i f g, violates (joined j m f g z)

def extra (a : Form) (b : Bool) := [plain true (if b then a else (Form.of .z).sub a)]

def component (u : Forms) (i : Fin 3) : Form := [u.x,u.y,u.z][i.val]'i.isLt

def offsetTest (j : EndJob) (f g : Face j.n) (i : Fin 3 × Bool) :=
  extra (component (delta (earlier j.d.packet j.s j.i f)
    (earlier j.d.packet j.s j.i g)) i.1) i.2

theorem six (a : Forms) (z : List Row) :
    z ∈ differs a ↔ ∃ i : Fin 3 × Bool, z = extra (component a i.1) i.2 := by
  simp [differs,signed,Prod.exists,Fin.exists_fin_succ,extra,component]
  tauto

theorem joined_ok (m : Mode) (hj : Fast w (fun x => (j x).word)) (hf : Idx w f)
    (hg : Idx w g) {a : X → List Row} (h : Sheets w a) :
    Sheets w (fun x => joined (j x) m (f x) (g x) (a x)) := by
  intro Y v e he
  exact ((panel m (hj.via e he) (hf.via e he)).append
    (panel m (hj.via e he) (hg.via e he))).append (h e he)

theorem offset_ok (i : Fin 3 × Bool) (hj : Fast w (fun x => (j x).word)) (hf : Idx w f)
    (hg : Idx w g) : Sheets w (fun x => offsetTest (j x) (f x) (g x) i) := by
  intro Y v e he
  have l := (readPathOK (hj.via e he) (hf.via e he)).push
  have r := (readPathOK (hj.via e he) (hg.via e he)).push
  have d := deltaOK l r
  have c : Aff v blank (fun y => component (delta
      (earlier (j (e y)).d.packet (j (e y)).s (j (e y)).i (f (e y)))
      (earlier (j (e y)).d.packet (j (e y)).s (j (e y)).i (g (e y)))) i.1) := by
    generalize i.1 = k
    fin_cases k
    · exact d.x
    · exact d.y
    · exact d.z
  unfold offsetTest extra
  apply TableOK.one
  apply Line.plainOK (Bit.const true)
  cases i.2
  · exact (Aff.of (.fixed 0)).minus c
  · exact c

end
end Bloom.Search.RealSpace.Radical.EndpointLayer

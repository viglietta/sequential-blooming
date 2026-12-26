import Blooming.SearchData

namespace Bloom.Search.Binary.Local
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps GateInit

abbrev Stack (z : Word) := List (Space.Frame (Masks.Mask (m z)))
abbrev State (z : Word) := Space.State (Masks.Mask (m z))

def stkCode (z : Word) (fs : Stack z) : Word :=
  (Space.frameCode (Masks.pack (m z)) fs).flatMap (Controller.field (m z + 2))

def Stk (k : ∀ z, Stack z) : Prop := PolyTime (fun z => stkCode z (k z))
def Enc (s : ∀ z, State z) : Prop := PolyTime (fun z => Controller.encode (s z))
def nxt (r : Bool) (z : Word) :=
  Space.next (answer r) (Masks.decode (m z)) (m z)
def Next (r : Bool) (s : ∀ z, State z) : Prop := Enc (fun z => nxt r z (s z))

variable {x y : Word → Nat} {a b : ∀ z, Masks.Mask (m z)}
    {u v : Word → Bool} {k : ∀ z, Stack z} {s t : ∀ z, State z}

theorem Stk.nil : Stk (fun _ => []) := const_poly []

theorem Stk.cons (p : Flag u) (d : Num x) (i : Num y) (ha : Mask a) (hb : Mask b)
    (hk : Stk k) : Stk (fun z => ⟨u z,x z,y z,a z,b z⟩ :: k z) :=
  cat_poly p.nat.field (cat_poly d.field (cat_poly i.field
    (cat_poly ha.field (cat_poly hb.field hk))))

theorem Enc.run (d : Num x) (ha : Mask a) (hb : Mask b) (hk : Stk k) :
    Enc (fun z => (.run (x z) (a z) (b z), k z)) :=
  cat_poly (Num.fixed 0).field (cat_poly d.field (cat_poly (Num.fixed 0).field
    (cat_poly ha.field (cat_poly hb.field hk))))

theorem Enc.more (d : Num x) (i : Num y) (ha : Mask a) (hb : Mask b) (hk : Stk k) :
    Enc (fun z => (.more (x z) (y z) (a z) (b z), k z)) :=
  cat_poly (Num.fixed 1).field (cat_poly d.field (cat_poly i.field
    (cat_poly ha.field (cat_poly hb.field hk))))

theorem Enc.done (p : Flag u) (hk : Stk k) :
    Enc (fun z => (.done (u z), k z)) :=
  cat_poly (Num.fixed 2).field (cat_poly p.nat.field (cat_poly (Num.fixed 0).field
    (cat_poly (Num.fixed 0).field (cat_poly (Num.fixed 0).field hk))))

theorem Enc.congr (hs : Enc s) (h : ∀ z, s z = t z) : Enc t :=
  (funext h : s = t) ▸ hs

theorem Enc.branch (hu : Flag u) (hs : Enc s) (ht : Enc t) :
    Enc (fun z => if u z then s z else t z) := by
  unfold Enc at *
  refine polyTime_congr (fun z => ?_) (cond_poly hu hs ht)
  dsimp only [List.headD_cons]
  cases u z <;> rfl

variable {r : Bool}

theorem Next.congr (hs : Next r s) (h : ∀ z, s z = t z) : Next r t :=
  (funext h : s = t) ▸ hs

theorem Next.branch (hu : Flag u) (hs : Next r s) (ht : Next r t) :
    Next r (fun z => if u z then s z else t z) := by
  unfold Next at *
  apply Enc.congr (Enc.branch hu hs ht)
  intro z
  dsimp only
  cases u z <;> rfl

theorem Next.run (r : Bool) (d : Num x) (ha : Mask a) (hb : Mask b) (hk : Stk k) :
    Next r (fun z => (.run (x z) (a z) (b z), k z)) := by
  apply Enc.congr (Enc.branch (d.eq (Num.fixed 0))
    (Enc.done ((ha.eq hb).or (Mask.gate r ha hb)) hk)
    (Enc.more d.pred power ha hb hk))
  intro z
  dsimp only [nxt]
  cases x z <;> simp [Space.next]

theorem Next.more (r : Bool) (d : Num x) (i : Num y) (ha : Mask a) (hb : Mask b) (hk : Stk k) :
    Next r (fun z => (.more (x z) (y z) (a z) (b z), k z)) := by
  apply Enc.congr (Enc.branch (i.eq (Num.fixed 0))
    (Enc.done (Flag.const false) hk)
    (Enc.run d ha i.pred.mask (Stk.cons (Flag.const false) d i.pred ha hb hk)))
  intro z
  dsimp only [nxt]
  cases y z <;> simp [Space.next]

structure Susp (r : Bool) (k : ∀ z, Stack z) : Prop where
  stored : Stk k
  finish : ∀ {u : Word → Bool}, Flag u → Next r (fun z => (.done (u z), k z))

theorem Susp.nil (r : Bool) : Susp r (fun _ => []) := by
  refine ⟨Stk.nil, fun {u} p => ?_⟩
  apply Enc.congr (Enc.done p Stk.nil)
  intro z
  dsimp only
  cases u z <;> rfl

theorem Susp.one (r : Bool) (p : Flag u) (d : Num x) (i : Num y) (ha : Mask a) (hb : Mask b) :
    Susp r (fun z => [⟨u z,x z,y z,a z,b z⟩]) := by
  refine ⟨Stk.cons p d i ha hb Stk.nil, fun {v} q => ?_⟩
  apply Enc.congr (Enc.branch q (Enc.branch p
    (Enc.done (Flag.const true) Stk.nil)
    (Enc.run d i.mask hb (Stk.cons (Flag.const true) d i ha hb Stk.nil)))
    (Enc.more d i ha hb Stk.nil))
  intro z
  dsimp only
  cases v z <;> cases u z <;> rfl

end Bloom.Search.Binary.Local

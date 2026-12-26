import Blooming.BitMachineTypes

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

def fields (k z i j n t : Nat) : Word :=
  pairWords (Controller.field 4 z)
    (pairWords (Controller.field (k+2) i)
      (pairWords (Controller.field (k+2) j)
        (pairWords (Controller.field (k+2) n) (Controller.field (k+2) t))))

def pack (k : Nat) : Reg → Word
  | .boot i => fields k 0 i 0 0 0
  | .scan i j n t => fields k 1 i j n t
  | .extra i j n t => fields k 2 i j n t
  | .cmp i j => fields k 3 i j 0 0
  | .second i j b => fields k (if b then 4 else 5) i j 0 0
  | .emit i b => fields k (if b then 6 else 7) i 0 0 0
  | .answer b => fields k (if b then 8 else 9) 0 0 0 0

def decode (i j n t z : Nat) : Reg :=
  if z = 0 then .boot i else
  if z = 1 then .scan i j n t else
  if z = 2 then .extra i j n t else
  if z = 3 then .cmp i j else
  if z = 4 then .second i j true else
  if z = 5 then .second i j false else
  if z = 6 then .emit i true else
  if z = 7 then .emit i false else
  if z = 8 then .answer true else
  .answer false

def parse (l : Word) := decode
  (Controller.value (firstWord (secondWord l)))
  (Controller.value (firstWord (secondWord (secondWord l))))
  (Controller.value (firstWord (secondWord (secondWord (secondWord l)))))
  (Controller.value (secondWord (secondWord (secondWord (secondWord l)))))
  (Controller.value (firstWord l))

theorem pack_length (k : Nat) (r : Reg) : (pack k r).length = 7*k+26 := by
  cases r <;> simp only [pack,fields,pairWords_length,Controller.length_field] <;> omega

theorem parse_fields {k z i j n t : Nat} (hz : z < 16) (hi : i ≤ 2*2^k)
    (hj : j ≤ 2*2^k) (hn : n ≤ 2*2^k) (ht : t ≤ 2*2^k) :
    parse (fields k z i j n t) = decode i j n t z := by
  have h {a : Nat} (s : a ≤ 2*2^k) : Controller.value (Controller.field (k+2) a) = a := by
    apply Controller.value_field
    have p : 0 < (2:Nat)^k := by positivity
    rw [pow_add];norm_num;omega
  simp only [parse,fields,firstWord_pair,secondWord_pair,h hi,h hj,h hn,h ht,
    Controller.value_field 4 z hz]

theorem parse_pack {k : Nat} {r : Reg} (h : r.fits (2^k)) : parse (pack k r) = r := by
  cases r <;> simp only [Reg.fits] at h <;> (try cases ‹Bool›)
  all_goals
    simp only [pack]
    rw [parse_fields (by decide) (by omega) (by omega) (by omega) (by omega)]
    rfl

variable {i j n t z : Word → Nat} {g : Word → Word}

theorem R.ifP {x y : Word → Reg} {p : Word → Prop} [DecidablePred p]
    (f : Flag (fun z => decide (p z))) (a : R x) (b : R y) :
    R (fun z => if p z then x z else y z) :=
  fun h e => branchP (f:=h) f (a h e) (b h e)

theorem decode_fast (hi : Num i) (hj : Num j) (hn : Num n) (ht : Num t) (hz : Num z) :
    R (fun a => decode (i a) (j a) (n a) (t a) (z a)) :=
  R.ifP (hz.eq (Num.fixed 0)) (R.boot hi) <|
  R.ifP (hz.eq (Num.fixed 1)) (R.scan hi hj hn ht) <|
  R.ifP (hz.eq (Num.fixed 2)) (R.extra hi hj hn ht) <|
  R.ifP (hz.eq (Num.fixed 3)) (R.cmp hi hj) <|
  R.ifP (hz.eq (Num.fixed 4)) (R.second hi hj true) <|
  R.ifP (hz.eq (Num.fixed 5)) (R.second hi hj false) <|
  R.ifP (hz.eq (Num.fixed 6)) (R.emit hi true) <|
  R.ifP (hz.eq (Num.fixed 7)) (R.emit hi false) <|
  R.ifP (hz.eq (Num.fixed 8)) (R.answer true) <|
  R.answer false

theorem parse_fast (p : PolyTime g) : R (fun a => parse (g a)) := by
  have q := polyTime_comp (g:=secondWord) secondWord_polyTime p
  have s := polyTime_comp (g:=secondWord) secondWord_polyTime q
  have t := polyTime_comp (g:=secondWord) secondWord_polyTime s
  exact decode_fast (Num.of_word (polyTime_comp (g:=firstWord) firstWord_polyTime q))
    (Num.of_word (polyTime_comp (g:=firstWord) firstWord_polyTime s))
    (Num.of_word (polyTime_comp (g:=firstWord) firstWord_polyTime t))
    (Num.of_word (polyTime_comp (g:=secondWord) secondWord_polyTime t))
    (Num.of_word (polyTime_comp (g:=firstWord) firstWord_polyTime p))

theorem counter (p : PolyTime g) (a : Num i) :
    PolyTime (fun z => Controller.field ((g z).length + 2) (i z)) := by
  refine polyTime_congr (fun z => ?_) (a.record (cat_poly p (const_poly [false,false])))
  simp only [List.length_append,List.length_cons,List.length_nil]

theorem fields_fast (p : PolyTime g) (z : Nat) (hi : Num i) (hj : Num j)
    (hn : Num n) (ht : Num t) :
    PolyTime (fun a => fields (g a).length z (i a) (j a) (n a) (t a)) :=
  pair_poly (const_poly _) (pair_poly (counter p hi)
    (pair_poly (counter p hj) (pair_poly (counter p hn) (counter p ht))))

theorem pack_fast {r : Word → Reg} (p : PolyTime g) (h : R r) :
    PolyTime (fun z => pack (g z).length (r z)) := by
  apply h (fun z a => pack (g z).length a)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => fields_fast p 0 i (Num.fixed 0) (Num.fixed 0) (Num.fixed 0)
  · exact fun i j n t => fields_fast p 1 i j n t
  · exact fun i j n t => fields_fast p 2 i j n t
  · exact fun i j => fields_fast p 3 i j (Num.fixed 0) (Num.fixed 0)
  · exact fun i j b => fields_fast p (if b then 4 else 5) i j (Num.fixed 0) (Num.fixed 0)
  · exact fun i b => fields_fast p (if b then 6 else 7) i (Num.fixed 0) (Num.fixed 0) (Num.fixed 0)
  · exact fun b => fields_fast p (if b then 8 else 9) (Num.fixed 0) (Num.fixed 0) (Num.fixed 0) (Num.fixed 0)

end Bloom.Search.RealSpace.Radical.Bits.Machine

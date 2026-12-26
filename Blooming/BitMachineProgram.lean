import Blooming.BitMachineActive

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

def frame (source path current tail : Word) : Word :=
  false :: pairWords source (pairWords path (pairWords current tail))

def push (k : Nat) (q : Bool → Reg) (tail : Word) :=
  pairWords (pairWords (pack k (q false)) (pack k (q true))) tail

def resume (source path tail : Word) (v : Bool) : Word :=
  if tail = [] then [true,v]
  else frame source (path.drop 2)
    (if v then secondWord (firstWord tail) else firstWord (firstWord tail))
    (secondWord tail)

def launch (k : Nat) (source path tail : Word) : Action → Word
  | .stop b => resume source path tail b
  | .go r => frame source path (pack k r) tail
  | .ask p i q =>
    frame source (Wire.dir p [] ++ path) (pack k (.boot i)) (push k q tail)

def setup (width : Word → Word) (w : Word) : Word :=
  frame w [] (pack (width w).length (.boot 0)) []

def update (width look : Word → Word) (z : Word) : Word :=
  let w := firstWord z.tail
  let l := firstWord (secondWord z.tail)
  let r := firstWord (secondWord (secondWord z.tail))
  let t := secondWord (secondWord (secondWord z.tail))
  let k := (width w).length
  launch k w l t (active look k w l r)

theorem update_frame (width look : Word → Word) (w l r t : Word) :
    update width look (frame w l r t) =
      launch (width w).length w l t (active look (width w).length w l r) := by
  simp only [update,frame,List.tail_cons,firstWord_pair,secondWord_pair]

theorem resume_push (k : Nat) (w l t : Word) (p : Port) (q : Bool → Reg) (b : Bool) :
    resume w (Wire.dir p [] ++ l) (push k q t) b = frame w l (pack k (q b)) t := by
  have ne : push k q t ≠ [] := by
    intro e
    have len := congrArg List.length e
    simp only [push,pairWords_length,List.length_nil] at len
    omega
  rw [resume,ite_eq_right ne]
  simp only [push,firstWord_pair,secondWord_pair]
  cases p <;> cases b <;> rfl

variable {width look w l r t : Word → Word}

theorem frame_fast (a : PolyTime w) (b : PolyTime l) (c : PolyTime r) (d : PolyTime t) :
    PolyTime (fun z => frame (w z) (l z) (r z) (t z)) :=
  cat_poly (const_poly [false]) (pair_poly a (pair_poly b (pair_poly c d)))

theorem setup_fast (p : PolyTime width) : PolyTime (setup width) :=
  frame_fast polyTime_id (const_poly []) (pack_fast p (R.boot (Num.fixed 0))) (const_poly [])

theorem resume_fast (a : PolyTime w) (b : PolyTime l) (c : PolyTime t) (v : Bool) :
    PolyTime (fun z => resume (w z) (l z) (t z) v) := by
  have top := polyTime_comp (g:=firstWord) firstWord_polyTime c
  have selected : PolyTime (fun z =>
      if v then secondWord (firstWord (t z)) else firstWord (firstWord (t z))) := by
    cases v
    · exact polyTime_comp firstWord_polyTime top
    · exact polyTime_comp secondWord_polyTime top
  have go := frame_fast a (drop_poly b (const_poly [false,false])) selected
    (polyTime_comp (g:=secondWord) secondWord_polyTime c)
  refine polyTime_congr (fun z => ?_)
    (cond_poly (eq_poly c (const_poly [])) (const_poly [true,v]) go)
  simp only [List.headD_cons,decide_eq_true_eq,resume,List.length_cons,List.length_nil]

theorem launch_fast (p : PolyTime width) (a : PolyTime w) (b : PolyTime l) (c : PolyTime t) :
    ReadAction (fun z => launch (width z).length (w z) (l z) (t z)) := by
  refine ⟨resume_fast a b c,fun h => frame_fast a b (pack_fast p h) c,?_⟩
  intro port i q hi hq
  exact frame_fast a (cat_poly (const_poly (Wire.dir port [])) b) (pack_fast p (R.boot hi))
    (pair_poly (pair_poly (pack_fast p (hq false)) (pack_fast p (hq true))) c)

theorem update_fast (p : PolyTime width) (q : PolyTime look) :
    PolyTime (update width look) := by
  have raw : PolyTime (fun z : Word => z.tail) := by
    refine polyTime_congr (fun z => ?_) (drop_poly polyTime_id (const_poly [false]))
    cases z <;> rfl
  have a := polyTime_comp (g:=firstWord) firstWord_polyTime raw
  have e := polyTime_comp (g:=secondWord) secondWord_polyTime raw
  have b := polyTime_comp (g:=firstWord) firstWord_polyTime e
  have f := polyTime_comp (g:=secondWord) secondWord_polyTime e
  have c := polyTime_comp (g:=firstWord) firstWord_polyTime f
  have d := polyTime_comp (g:=secondWord) secondWord_polyTime f
  have k := polyTime_comp (g:=width) p a
  exact active_fast q k a b c _ (launch_fast k a b d)

end Bloom.Search.RealSpace.Radical.Bits.Machine

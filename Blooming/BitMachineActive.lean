import Blooming.BitMachineStep
import Blooming.BitMachineRecord

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

def readTag (v : Word) : Label :=
  if v = [false,false] then .lit false else
  if v = [false,true] then .lit true else
  if v = [true,false] then .op false else
  if v = [true,true] then .op true else .cond

theorem read_label (l : Label) : readTag (label l) = l := by
  cases l <;> (try cases ‹Bool›) <;> rfl

variable {v g w l : Word → Word} {r : Word → Reg}

theorem label_fast (h : PolyTime v) (f : Word → Label → Word)
    (c : ∀ b, PolyTime (fun z => f z b)) :
    PolyTime (fun z => f z (readTag (v z))) := by
  unfold readTag
  exact branchP (f:=f) (eq_poly h (const_poly _)) (c _) <|
    branchP (f:=f) (eq_poly h (const_poly _)) (c _) <|
    branchP (f:=f) (eq_poly h (const_poly _)) (c _) <|
    branchP (f:=f) (eq_poly h (const_poly _)) (c _) (c _)

theorem index_fast (p : PolyTime g) (h : R r) :
    PolyTime (fun z => Controller.field ((g z).length+2) (index (r z))) := by
  have q := counter p (Num.fixed 0)
  apply h (fun z a => Controller.field ((g z).length+2) (index a))
  exact ⟨fun a => counter p a,fun _ _ _ _ => q,fun _ _ _ _ => q,fun _ _ => q,
    fun _ _ _ => q,fun _ _ => q,fun _ => q⟩

theorem index_fit {k : Nat} {a : Reg} (h : a.fits (2^k)) :
    index a < 2^(k+2) := by
  have p : 0 < (2:Nat)^k := by positivity
  rw [pow_add]
  cases a <;> simp only [Reg.fits,index] at * <;> norm_num
  omega

def active (look : Word → Word) (k : Nat) (source path current : Word) :=
  let a := parse current
  let bit := Controller.field (k+2) (index a)
  act (2^k) a (readTag (look (pairWords source (pairWords path bit))))

theorem active_fast {look : Word → Word} (h : PolyTime look) (p : PolyTime g)
    (a : PolyTime w) (b : PolyTime l) (c : PolyTime v) :
    A (fun z => active look (g z).length (w z) (l z) (v z)) := by
  have r := parse_fast c
  have cmd := polyTime_comp (g:=look) h (pair_poly a (pair_poly b (index_fast p r)))
  intro f e
  exact label_fast cmd (fun z t => f z (act (2^(g z).length) (parse (v z)) t))
    (fun t => r _ (caseOp (Num.exponential p) e t))

def Reads (look : Word → Word) (w : Word) (o : Oracle) :=
  ∀ l bits, look (pairWords w (pairWords (route l) bits)) = label (o l (Controller.value bits))

theorem active_ok {o : Oracle} {look : Word → Word} {k : Nat} {a : Reg}
    {w : Word} (O : Reads look w o) (l : List Port) (h : a.fits (2^k)) :
    active look k w (route l) (pack k a) = act (2^k) a (o l (index a)) := by
  simp only [active,parse_pack h,O l,read_label,Controller.value_field _ _ (index_fit h)]

end Bloom.Search.RealSpace.Radical.Bits.Machine

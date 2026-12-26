import Blooming.BitMachineRows
import Blooming.RealSpaceIteration
import Blooming.FeasibleSpace

namespace Bloom.Search.Binary.Turn
open Bridge Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open Gen RealSpace
open Bridge.GateInit
open RealSpace.Radical.Bits.Machine (Service)
namespace Total

def wrap (c v : Word) := false :: pairWords c (v.take c.length)
def step (f : Word → Word) (z : Word) :=
  let c := firstWord z.tail
  let v := f (secondWord z.tail)
  if Controller.value c = 0 then [true,false]
  else if v.headD false then [true,(v.drop 1).headD false]
  else wrap (Controller.field c.length (Controller.value c - 1)) v

def start (c k : Nat) (f : Word → Word) (w : Word) :=
  wrap (List.replicate (powerBound c k w.length + 1) false ++ [true]) (f w)

theorem wrap_fast {a b : Word → Word} (p : PolyTime a) (q : PolyTime b) :
    PolyTime (fun z => wrap (a z) (b z)) :=
  cat_poly (const_poly [false]) (pair_poly p (take_poly q p))

theorem start_fast {f : Word → Word} (c k : Nat) (p : PolyTime f) :
    PolyTime (start c k f) := by
  have s := cat_poly (RealSpace.Radical.Bits.Machine.clock_fast c k) (const_poly [false])
  refine polyTime_congr (fun z => ?_)
    (wrap_fast (cat_poly (repeat_poly false s) (const_poly [true])) p)
  simp only [start,List.length_append,List.length_cons,List.length_nil,
    RealSpace.Radical.Bits.Machine.clock_length]

theorem step_fast {f : Word → Word} (p : PolyTime f) : PolyTime (step f) := by
  have tail : PolyTime (fun z : Word => z.tail) := by
    refine polyTime_congr (fun z => ?_) (drop_poly polyTime_id (const_poly [false]))
    cases z <;> rfl
  have c := polyTime_comp (g:=firstWord) firstWord_polyTime tail
  have v := polyTime_comp (g:=f) p (polyTime_comp (g:=secondWord) secondWord_polyTime tail)
  have out := cond_poly (drop_poly v (const_poly [false]))
    (const_poly [true,true]) (const_poly [true,false])
  have n := GateAdvance.Num.of_word c
  have go := wrap_fast (n.pred.record c) v
  refine polyTime_congr (fun z => ?_) (cond_poly (n.eq (GateAdvance.Num.fixed 0))
    (const_poly [true,false]) (cond_poly v out go))
  simp only [step,List.headD_cons,decide_eq_true_eq,List.length_cons,List.length_nil]
  cases ((f (secondWord z.tail)).drop 1).headD false <;> rfl

theorem wrap_small (c v : Word) : (wrap c v).length ≤ 3*c.length + 2 := by
  rw [wrap,List.length_cons,pairWords_length,List.length_take];omega

theorem decrease (c : Word) :
    Controller.value (Controller.field c.length (Controller.value c - 1)) =
    Controller.value c - 1 :=
  Controller.value_field _ _ (lt_of_le_of_lt (Nat.sub_le ..) (Controller.value_bound c))

theorem value_start (n : Nat) :
    Controller.value (List.replicate n false ++ [true]) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Controller.value,ih,pow_succ]
    simp [Nat.mul_comm]

theorem step_wrap (f : Word → Word) (c v : Word) :
    step f (wrap c v) =
    let y := f (v.take c.length)
    if Controller.value c = 0 then [true,false]
    else if y.headD false then [true,(y.drop 1).headD false]
    else wrap (Controller.field c.length (Controller.value c - 1)) y := by
  simp only [step,wrap,List.tail_cons,firstWord_pair,secondWord_pair]

theorem trace (f : Word → Word) (c v : Word) (p : Nat) (b : 3*c.length+2 ≤ p) :
    ∃ y, Cycle.Trace (step f) p (wrap c v) y := by
  induction c using (measure Controller.value).wf.induction generalizing v with
  | h c ih =>
    have s := (wrap_small c v).trans b
    by_cases d : Controller.value c = 0
    · exact ⟨false,.finish s (by change step f (wrap c v) = _; rw [step_wrap];simp [d])⟩
    let z := f (v.take c.length)
    by_cases e : z.headD false = true
    · exact ⟨(z.drop 1).headD false,.finish s (by change step f (wrap c v) = _; rw [step_wrap];simp only [d,ite_false];rw [ite_eq_left e])⟩
    let t := Controller.field c.length (Controller.value c - 1)
    have h : Controller.value t < Controller.value c := by rw [decrease];omega
    obtain ⟨y,r⟩ := ih t h z (by simpa [t,Controller.length_field] using b)
    refine ⟨y,.next s ?_ r⟩
    change step f (wrap c v) = _; rw [step_wrap]
    simp only [d,ite_false];rw [ite_eq_right e];rfl

end Total
end Bloom.Search.Binary.Turn

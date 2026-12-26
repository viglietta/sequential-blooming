import Blooming.EmitPlaneBuild
import Blooming.EnvelopeFan
import Blooming.ScaleBudget

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Compact.Emit
open Target (PointQ)
open Cert.Ref.Axes (Group)
noncomputable section

abbrev Site (d : Fixed) := Pattern.Slot (d.m+2) (Compact.Aux d.m d.G.length)
abbrev size (d : Fixed) := Logic.N (register d)
abbrev Hit := Mark size
abbrev input := more encode size
def atSite (x : Hit) := Pattern.slotAt (register x.1) x.2

def tag {d : Fixed} : Site d → Word
  | .Y p => name (n:=d.G.length) (.inr (.inl p))
  | .X p => name (n:=d.G.length) (.inl p)
  | .z => []
  | .aux a => name (n:=d.G.length) (.inr (.inr a))

theorem tags : Fast encode (fun d =>
    encodeList ((Pattern.slots (register d)).map (tag (d:=d)))) := by
  have k := width.add (Len.const 2)
  have a := names k [false]
  have b := names k [true,false]
  have p := snames width raw_graph.number [true,true,false]
  have q := snames width raw_graph.number [true,true,true,false]
  have r := names k [true,true,true,true,false]
  let s := quote [true,true,true,true,true]
  have u := p.cat (q.cat (r.cat (Fast.const s)))
  apply Fast.change (((b.cat (Fast.const (quote []))).cat u).cat a)
  intro d
  have e : (register d).as = Compact.more d.m d.G.length := rfl
  simp only [Pattern.slots,e,Compact.more,List.map_append,List.map_map,Function.comp_def,app,name,
    merge,List.map_cons,List.map_nil,encodeList,tag]
  rfl

theorem tag_time : Fast input (fun x => tag (d:=x.1) (atSite x)) := by
  apply Fast.change (((tags.lift size).pair (idx encode size)).call nthWord_polyTime)
  intro x
  rw [nthWord_spec]
  have t : x.2.val < (Pattern.slots (register x.1)).length := by
    rw [Pattern.slots_length]
    exact x.2.isLt
  simp [rep,List.getD_eq_getElem?_getD,t,atSite,Pattern.slotAt]

def group {d : Fixed} : Site d → Group
  | .X _ => .X
  | .Y _ => .Y
  | .z => .selector
  | .aux _ => .aux

def weight {d : Fixed} : Site d → ℚ
  | .X p => ((register d).weight (.inl p) : ℚ)
  | .Y p => ((register d).weight (.inr (.inl p)) : ℚ)
  | .z => Logic.K (register d)
  | .aux a => ((register d).weight (.inr (.inr a)) : ℚ)

def feeX {d : Fixed} (s : Site d) := decide (s = .X (Compact.first d.m,true))
def feeY {d : Fixed} (s : Site d) := decide (s = .Y (Compact.second d.m,true))

private theorem prefix_eq (d : Fixed) (s : Site d) :
    (decide (tag (d:=d) s = []) = decide (group (d:=d) s = .selector)) ∧
    (decide ((tag (d:=d) s).take 1 = [false]) = decide (group (d:=d) s = .X)) ∧
    (decide ((tag (d:=d) s).take 2 = [true,false]) = decide (group (d:=d) s = .Y)) ∧
    (decide ((tag (d:=d) s).take 2 = [true,true]) = decide (group (d:=d) s = .aux)) := by
  cases s <;> simp [tag,name,merge,pairName,group]

theorem kind_time (g : Group) : Bit input (fun x => decide (group (d:=x.1) (atSite x) = g)) := by
  cases g with
  | selector => exact (tag_time.eq (Fast.const [])).change fun x => congrArg (fun t => [t]) (prefix_eq x.1 (atSite x)).1
  | X => exact ((tag_time.take (Len.const 1)).eq (Fast.const [false])).change fun x => congrArg (fun t => [t]) (prefix_eq x.1 (atSite x)).2.1
  | Y => exact ((tag_time.take (Len.const 2)).eq (Fast.const [true,false])).change fun x => congrArg (fun t => [t]) (prefix_eq x.1 (atSite x)).2.2.1
  | aux => exact ((tag_time.take (Len.const 2)).eq (Fast.const [true,true])).change fun x => congrArg (fun t => [t]) (prefix_eq x.1 (atSite x)).2.2.2

private theorem fee_eq (d : Fixed) (s : Site d) :
    (decide (tag (d:=d) s = [false,true]) = feeX (d:=d) s) ∧
    (decide (tag (d:=d) s = [true,false,true,true]) = feeY (d:=d) s) := by
  have u : [false,true] = name (n:=d.G.length) (Compact.X (Compact.first d.m,true)) := rfl
  have v : [true,false,true,true] = name (n:=d.G.length) (Compact.Y (Compact.second d.m,true)) := rfl
  rw [u,v]
  cases s with
  | z => exact ⟨rfl,rfl⟩
  | _ => simp [tag,feeX,feeY,unique_name.eq_iff,Compact.X,Compact.Y]

theorem x_time : Bit input (fun x => feeX (d:=x.1) (atSite x)) :=
  (tag_time.eq (Fast.const [false,true])).change fun x =>
    congrArg (fun t => [t]) (fee_eq _ (atSite x)).1

theorem y_time : Bit input (fun x => feeY (d:=x.1) (atSite x)) :=
  (tag_time.eq (Fast.const [true,false,true,true])).change fun x =>
    congrArg (fun t => [t]) (fee_eq _ (atSite x)).2

open TargetRuntime.BinaryArithmetic in
private theorem weight_rule (d : Fixed) (s : Site d) :
    (if group (d:=d) s = .selector then (Logic.K (register d) : ℚ) else
      (value (weightOut (pairWords (Compact.Emit.rows (Compact.table d.G d.a d.b)) (tag (d:=d) s))) : ℚ)) =
      weight (d:=d) s := by
  cases s <;> simp only [group,tag,weight,weight_correct] <;> rfl

theorem read_weight : Q input (fun x => weight (d:=x.1) (atSite x)) := by
  have b := from_binary (((print_time.lift size).pair tag_time).call weight_time)
  apply Fast.change ((kind_time .selector).branch (total_time.lift size) b)
  intro x
  dsimp only
  rw [← weight_rule]
  simp only [decide_eq_true_eq,apply_ite ratWord]

theorem threshold_time : Q encode (fun v => ((register v).T : ℚ)) := by
  apply Fast.change (from_binary (print_time.call target_time))
  intro v
  dsimp only
  rw [← threshold_spec v]
  rfl

end
end Bloom.Plan.EmitPlane.Instrument

import Blooming.EmitPlaneWitness
import Blooming.CommandFraction

namespace Bloom.Plan.EmitPlane
open Compact Compact.Emit Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
noncomputable section

theorem selector_pos (v : Fixed) : (selector v.G v.a v.b).val = 2*(v.m+2) := by
  change (Pattern.slots (register v)).idxOf .z = _
  simp only [Pattern.slots,List.append_assoc]
  rw [List.idxOf_append_of_notMem (by simp),List.length_map,Pattern.pairs_length]
  simp

theorem spare_pos (v : Fixed) :
    (Pattern.coord (register v) (.aux (spare v.m v.G.length))).val = 8*v.m + 4*v.G.length + 11 := by
  change (Pattern.slots (register v)).idxOf (.aux (spare v.m v.G.length)) = _
  have r : (register v).as = Compact.more v.m v.G.length := rfl
  simp only [Pattern.slots,r,Compact.more,List.map_append,List.map_map,Function.comp_def,
    List.append_assoc]
  rw [List.idxOf_append_of_notMem (by simp)]
  rw [List.idxOf_append_of_notMem (by simp)]
  rw [List.idxOf_append_of_notMem (by simp [spare])]
  rw [List.idxOf_append_of_notMem (by simp [spare])]
  rw [List.idxOf_append_of_notMem (by simp [spare])]
  simp [sideBits,spare,Pattern.pairs_length]
  omega

theorem selector_time : Len encode (fun v => (selector v.G v.a v.b).val) :=
  ((width.add (Len.const 2)).times 2).change (fun v => by dsimp only; rw [selector_pos])

theorem spare_time : Len encode (fun v =>
    (Pattern.coord (register v) (.aux (spare v.m v.G.length))).val) :=
  (((width.times 8).add (raw_graph.number.times 4)).add (Len.const 11)).change
    (fun v => by dsimp only; rw [spare_pos])

private theorem flags_time (l : List Trace.Flag) :
    Fast encode (fun v => encodeMoves (l.map (Pattern.flag (register v)))) := by
  induction l with
  | nil => exact Fast.const []
  | cons h _ ih => exact (number_time (data_time.add (Len.const (Pattern.flagId h).val))).cat ih

theorem instructions_time :
    Fast encode (fun v => encodeMoves (instructions v.G v.a v.b)) := by
  let openPart := (flags_time Route.pre).cat load_time
  let z := number_time selector_time
  let middle := (((openPart.cat z).cat (flags_time Route.arrive)).cat z).cat (number_time spare_time)
  apply Fast.change (((middle.cat (flags_time Route.depart)).cat unload_time).cat (flags_time Route.post))
  intro v
  simp only [instructions,Plan.order,encodeMoves,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  rfl

theorem command_time : Fast encode (fun v => Plan.command v) := by
  have count : Len encode (fun v => (instructions v.G v.a v.b).length) :=
    ((data_time.add (Len.const 16)).add (Len.const 1)).change (fun v => by
      dsimp only
      rw [(Plan.instructions_size v).2.1]
      rfl)
  exact (((number_time selector_time).cat fraction_time).cat (number_time count)).cat
    instructions_time

theorem command_original : Fast original (fun i => Plan.command (fixed i)) :=
  command_time.via fixed transducer

end
end Bloom.Plan.EmitPlane

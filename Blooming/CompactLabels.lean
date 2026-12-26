import Blooming.CompactPrint

namespace Bloom.Compact.Emit
open Search.Binary.Gen
open Bridge Complexity ConvexUnfolding
open SectionE.RegisteredPairMaps SectionF.RegisteredListFold
open SectionI.Reg (rep)
open Logic (Pair pairs)

variable {D : Type} {w : D → Word} {k : D → Nat}

theorem names (len : Len w k) (p : Word) :
    Fast w (fun x => encodeList ((pairs (k x)).map (fun i => p ++ pairName i))) := by
  have one (b : Bool) := frame ((Fast.const (p ++ [b])).cat (idx w k))
  apply Fast.change (loop len ((one true).cat (one false)))
  intro x
  simp only [cells,List.flatMap_map,pairs,List.flatMap_assoc,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.append_assoc,pairName]
  rfl

theorem snames {n : D → Nat} (len : Len w k) (ct : Len w n) (p : Word) :
    Fast w (fun x => encodeList ((sideBits (k x) (n x)).map (fun i => p ++ sideName i))) := by
  have h := (names ct (p ++ [false])).cat
    ((names len (p ++ [true,false])).cat (Fast.const (quote (p ++ [true,true]))))
  apply Fast.change h
  intro x
  simp only [sideBits,List.map_append,List.map_map,Function.comp_def,app,sideName,merge,
    List.map_cons,List.map_nil,List.append_assoc,encodeList,quote]
  rfl

theorem list_all {n : D → Nat} (len : Len w k) (ct : Len w n) :
    Fast w (fun x => order (all (k x) (n x))) := by
  have l := len.add (Len.const 2)
  have a := names l [false]
  have b := names l [true,false]
  have p := snames len ct [true,true,false]
  have q := snames len ct [true,true,true,false]
  have r := names l [true,true,true,true,false]
  let s := quote [true,true,true,true,true]
  apply Fast.change (a.cat (b.cat (p.cat (q.cat (r.cat (Fast.const s))))))
  intro x
  simp only [order,all,Compact.more,List.map_append,List.map_map,Function.comp_def,app,name,
    merge,List.map_cons,List.map_nil,encodeList]
  rfl

theorem raw_left : Fast encode (fun x => List.ofFn x.a) :=
  ⟨_,firstWord_polyTime,fun _ => firstWord_pair _ _⟩

theorem raw_right : Fast encode (fun x => List.ofFn x.b) :=
  ⟨_,firstWord_polyTime.comp secondWord_polyTime,fun _ => by
    rw [Function.comp_apply,encode,secondWord_pair,firstWord_pair]⟩

theorem width : Len encode Fixed.m :=
  raw_left.len.change (fun x => by simp)

theorem raw_graph : Data encode Fixed.G := by
  have t : Fast encode (fun x => NCLWord.unary x.G.length ++ x.G.flatMap NCLWord.node) :=
    ⟨_,secondWord_polyTime.comp secondWord_polyTime,fun _ => by
      rw [Function.comp_apply,encode,secondWord_pair,secondWord_pair]⟩
  exact ⟨start_length t,suffix t⟩

theorem sites : Fast encode (fun x => order (all x.m x.G.length)) :=
  list_all width raw_graph.number

end Bloom.Compact.Emit

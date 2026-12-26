import Blooming.OnceLogicSwitch

namespace Bloom.Once.Switch

open Search.Binary.Gen Compact.Emit Bridge Complexity
open SingleCut.Marked (Lit Node)
open Compact (Net)
variable {D : Type} {w : D → Word} {n : D → Nat} {G : ∀ d, Net (n d)}

theorem emitPad (len : Len w n) (x y : Bool) :
    Fast w (fun d => List.ofFn (pad (n:=n d) x y)) := by
  apply Fast.change ((Fast.const [x,y,false]).cat (len.add len))
  intro d
  simp [pad,List.ofFn_succ,ConvexUnfolding.SectionI.Reg.rep]

theorem emitPlus (i : ∀ d, Fin (n d)) (idx : Len w (fun d => (i d).val)) (s : Bool) :
    Fast w (fun d => NCLWord.literal (plus (i d),s)) :=
  (Bit.const s).cat (idx.add (Len.const 3)).code

theorem emitMinus (len : Len w n) (i : ∀ d, Fin (n d)) (idx : Len w (fun d => (i d).val))
    (s : Bool) : Fast w (fun d => NCLWord.literal (minus (i d),s)) :=
  (Bit.const s).cat ((len.add idx).add (Len.const 3)).code

theorem emitWire (len : Len w n) {l : ∀ d, Lit (Fin (n d))} (e : Port w l) :
    Fast w (fun d => NCLWord.literal (wire (l d))) := by
  apply (e.sign.branch (emitPlus (n:=n) (fun d => (l d).1) e.index true)
    (emitMinus len (fun d => (l d).1) e.index true)).change
  intro d
  simp only [wire]
  split <;> rfl

theorem emitLift (len : Len w n) {v : ∀ d, Node (Fin (n d))} (e : Row w v) :
    Fast w (fun d => NCLWord.node (lift (v d))) := by
  apply Fast.change (e.tag.cat (((emitWire len e.gate1).cat (emitWire len e.gate2)).cat
    (emitWire len e.gate3)))
  intro d
  dsimp only
  cases v d <;> rfl

theorem emitNodes (len : Len w n) (data : Data w G) :
    Fast w (fun d => ((G d).map lift).flatMap NCLWord.node) := by
  let k d := (G d).length
  have sub : Data (Search.Binary.Gen.more w k) (fun d => G d.1) :=
    ⟨data.number.lift k,data.nodes.lift k⟩
  have p := emitLift (len.lift k) (sub.row (fun d => d.2) (idx w k))
  apply Fast.change (loop data.number p)
  intro d
  rw [List.flatMap_map]
  exact flatten (G d) (fun v => NCLWord.node (lift v))

theorem emitTotal (len : Len w n) :
    Fast w (fun d => ((List.finRange (n d)).map total).flatMap NCLWord.node) := by
  let j : ∀ x : Mark n, Fin (n x.1) := fun x => x.2
  have p := emitPlus (n:=fun x : Mark n => n x.1) j (idx w n) true
  have q := emitMinus (len.lift n) j (idx w n) true
  apply Fast.change (loop len ((Bit.const false).cat ((p.cat q).cat q)))
  intro d
  rw [List.flatMap_map]
  rfl

theorem emitConsistent (len : Len w n) :
    Fast w (fun d => ((List.finRange (n d)).map consistent).flatMap NCLWord.node) := by
  let j : ∀ x : Mark n, Fin (n x.1) := fun x => x.2
  have p := emitPlus (n:=fun x : Mark n => n x.1) j (idx w n) false
  have q := emitMinus (len.lift n) j (idx w n) false
  apply Fast.change (loop len ((Bit.const false).cat (((Fast.const
    (NCLWord.literal (enabled 0,false))).cat p).cat q)))
  intro d
  rw [List.flatMap_map]
  rfl

theorem emitNetwork (len : Len w n) (data : Data w G) :
    Data w (fun d => network (G d)) := by
  constructor
  · refine (((len.add len).add data.number).add (Len.const 1)).change fun d => ?_
    simp [network,Nat.add_assoc]
  · apply Fast.change ((Fast.const (NCLWord.node (switch 0))).cat
      (((emitTotal len).cat (emitConsistent len)).cat (emitNodes len data)))
    intro d
    simp only [network,List.flatMap_cons,List.flatMap_append]
    rfl

theorem emitFixed (len : Len w n) (data : Data w G) :
    Fast w (fun d => Compact.Emit.encode (fixed (G d))) := by
  have e := emitNetwork len data
  exact (emitPad len true false).pair ((emitPad len false true).pair (e.number.code.cat e.nodes))

end Bloom.Once.Switch

import Blooming.OnceLogicMachine
import Bridge.PortWrite
import Bridge.SimPort
import Bridge.TwoTime
import Complexity.CookLevinEmitter
import Complexity.StackTableauMachineBounds

namespace Bloom.Once.Source
open Bridge Complexity Compact.Emit Search.Binary.Gen

theorem formulas (L : Language) (h : InNP L) :
    ∃ F : Word → SAT.CNF, PolyTime (fun w => SAT.encode (F w)) ∧
      (∀ w, PortWrite.Good (F w)) ∧ ∀ w, L w ↔ SAT.Satisfiable (F w) := by
  obtain ⟨e,a⟩ := CookLevinEmitter.inNP_emitter h
  let f (w : Word) := e.emit w (CookLevinEmitter.inputEnv w)
  have machine : PolyTime (fun w => SAT.encode (f w)) :=
    StackTableauEmitter.polyTime_emitter e
  refine ⟨fun w => TwoRows.shorter (f w),?_,fun w => Sim.chain_good _ _,?_⟩
  · simp only [← TwoRows.stack_chain]
    exact TwoRows.reduce_poly.comp machine
  intro w
  have eq := ChainThreeSAT.chainCNF_equisatisfiable (SAT.encode (f w)).length (f w)
    (ChainThreeSAT.decoded_below_length (SAT.decode_encode (f w)))
  exact (a w).trans ((SAT.SAT_encode_iff (f w)).trans eq.symm)

theorem signed (F : SAT.CNF) (h : PortWrite.Good F) :
    SAT.Satisfiable F ↔ ∃ x, SingleCut.Marked.valid (PortWrite.nodes F) x := by
  constructor
  · rintro ⟨y,p⟩
    exact ⟨fun i => y i.val,(PortWrite.valid_iff F h _ y (fun _ => rfl)).mpr p⟩
  · rintro ⟨x,p⟩
    let y : SAT.Assignment := fun i => if b : i < PortWrite.n F then x ⟨i,b⟩ else false
    exact ⟨y,(PortWrite.valid_iff F h x y (fun i => by simp only [y,dite_eq_left i.isLt])).mp p⟩

theorem data {D : Type} (F : D → SAT.CNF) (h : ∀ d, PortWrite.Good (F d)) :
    let w d := SAT.encode (F d)
    Len w (fun d => PortWrite.n (F d)) ∧ Data w (fun d => PortWrite.nodes (F d)) := by
  intro w
  have a := Fast.self w
  refine ⟨a.len.add (Len.const 1),?_,?_⟩
  · simp only [PortWrite.nodes,List.length_map]
    apply start_length (v:=fun d => SAT.writeValues SAT.encodeClause (F d))
    apply a.change
    intro d
    simp [w,SAT.encode,SAT.writeList,PortWrite.numeral]
  · exact ⟨_,PortWrite.orWord_poly,fun d => PortWrite.orWord_spec _ (h d)⟩

theorem reduction (L : Language) (h : InNP L) :
    ∃ (n : Word → Nat) (G : ∀ w, Compact.Net (n w)),
      PolyTime (fun w => encode (Switch.fixed (G w))) ∧
        ∀ w, L w ↔ Both (Switch.network (G w)) (Switch.left (n w)) (Switch.right (n w)) := by
  obtain ⟨F,p,g,s⟩ := formulas L h
  obtain ⟨n,d⟩ := data F g
  refine ⟨_,fun w => PortWrite.nodes (F w),?_,?_⟩
  · exact ((Switch.emitFixed n d).via id
      (show Fast (fun w => w) (fun w => SAT.encode (F w)) from ⟨_,p,fun _ => rfl⟩)).done
  intro w
  exact (s w).trans ((signed _ (g w)).trans (Switch.exact _).symm)

end Bloom.Once.Source

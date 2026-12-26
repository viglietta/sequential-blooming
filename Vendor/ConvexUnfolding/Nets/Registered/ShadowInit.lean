module

public import ConvexUnfolding.Nets.Registered.ShadowOverlay
public import ConvexUnfolding.Polyhedron.Generator.MacroStores
public import ConvexUnfolding.Nets.Registered.CoreAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The initial shadow store (macro prefix)

Module `ConvexUnfolding.Nets.Registered.ShadowInit`.

The SSA program starts with the literal fixed macro circuit `MacroCircuitData.program`. The
initial keyed store `MacroStores.initial env n` consists of register triples of that program:
`MacroCircuitData.pointRegisters` for the 14 macro points (labels shifted as in `initialPoints`) and
`MacroCircuitData.normalRegisters` for the 24 macro normals (`normalTable (seedCells env n)`).

Proved: `regs_bound` (every macro register index is below the program length; one kernel
`decide` on literal data), `shadowInit_rel : run [] program = some env →
SRel env (S0 n) (MacroStores.initial env n)`, and `env_ne_nil`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.HistoryPlan (Labels mapLabels)
open ConvexUnfolding.SectionC.KeyedInterpreter (State SameFace)
open ConvexUnfolding.SectionC.PairedHistory (Cell)

/-- Shadow of `MacroStores.initialPoints`. -/
def sPoints0 (n v : Nat) : Option R3 :=
  if v<10 then SectionC.MacroCircuitData.pointRegisters[v]?
  else if 285+n≤v ∧ v<289+n then SectionC.MacroCircuitData.pointRegisters[v-275-n]?
  else none

/-- Shadow of `MacroStores.seedCells`: labels and normal registers. -/
def sCells0 (n : Nat) : List (Labels × R3) :=
  (SectionC.MacroCircuitData.faces.zip SectionC.MacroCircuitData.normalRegisters).map fun p =>
    (mapLabels (SectionC.FixedGuardConstruction.sourceShift n) (mapLabels SectionC.FixedGuardData.rootLabel p.1),p.2)

/-- Shadow of `MacroStores.normalTable`. -/
def sTable : List (Labels × R3) → Labels → Option R3
  | [],_ => none
  | c::cs,q => if SameFace q c.1 then some c.2 else sTable cs q

/-- The initial shadow state. -/
def S0 (n : Nat) : SState := ⟨sPoints0 n,sTable (sCells0 n),SectionC.MacroCircuitData.program⟩

theorem regs_bound : ∀ r, r∈SectionC.MacroCircuitData.pointRegisters++SectionC.MacroCircuitData.normalRegisters →
    r.1<SectionC.MacroCircuitData.program.length ∧ r.2.1<SectionC.MacroCircuitData.program.length ∧
      r.2.2<SectionC.MacroCircuitData.program.length := by
  have h : (SectionC.MacroCircuitData.pointRegisters++SectionC.MacroCircuitData.normalRegisters).all
      (fun r => decide (r.1<SectionC.MacroCircuitData.program.length ∧
        r.2.1<SectionC.MacroCircuitData.program.length ∧ r.2.2<SectionC.MacroCircuitData.program.length))=true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem idx_expressionAt {env : List Node} {i : Nat} (hi : i<env.length) :
    IdxN env i (SectionC.MacroCircuitLift.expressionAt env i) :=
  ⟨env[i],List.getElem?_eq_getElem hi,by simp [SectionC.MacroCircuitLift.expressionAt,List.getElem?_eq_getElem hi]⟩

theorem idx3_expression3 {env : List Node} (hlen : env.length=SectionC.MacroCircuitData.program.length)
    {r : R3} (hr : r∈SectionC.MacroCircuitData.pointRegisters++SectionC.MacroCircuitData.normalRegisters) :
    Idx3 env r (SectionC.MacroCircuitLift.expression3 env r) := by
  obtain ⟨h1,h2,h3⟩ := regs_bound r hr
  exact ⟨idx_expressionAt (by omega),idx_expressionAt (by omega),idx_expressionAt (by omega)⟩

theorem sTable_rel {env : List Node} :
    ∀ {cs : List Cell} {scs : List (Labels × R3)},
      ListRel (fun c sc => c.labels=sc.1 ∧ Idx3 env sc.2 c.facet.normal) cs scs →
      ∀ q, OptRel (Idx3 env) (sTable scs q) (SectionC.MacroStores.normalTable cs q)
  | _,_,.nil,_ => trivial
  | _,_,.cons h t,q => by
    simp only [sTable,SectionC.MacroStores.normalTable]
    rw [h.1]
    split
    · exact h.2
    · exact sTable_rel t q

theorem env_length {env : List Node}
    (h : SectionC.CircuitProgram.run [] SectionC.MacroCircuitData.program=some env) :
    env.length=SectionC.MacroCircuitData.program.length := by
  simpa using run_length _ _ _ h

theorem env_ne_nil {env : List Node}
    (h : SectionC.CircuitProgram.run [] SectionC.MacroCircuitData.program=some env) : env≠[] := by
  intro he
  have := env_length h
  rw [he] at this
  have hp : 0<SectionC.MacroCircuitData.program.length := by decide +kernel
  simp at this; omega

/-- **The initial shadow store mirrors `MacroStores.initial`.** -/
theorem shadowInit_rel {env : List Node} (n : Nat)
    (h : SectionC.CircuitProgram.run [] SectionC.MacroCircuitData.program=some env) :
    SRel env (S0 n) (SectionC.MacroStores.initial env n) := by
  have hlen := env_length h
  have hcor : ∀ e, e∈env → e.Correct := SectionC.CircuitProgram.run_correct [] _ env (by simp) h
  refine ⟨h,hcor,?_,?_⟩
  · intro v
    have key : ∀ k : Nat, OptRel (Idx3 env) (SectionC.MacroCircuitData.pointRegisters[k]?)
        ((SectionC.MacroCircuitLift.points env)[k]?) := by
      intro k
      simp only [SectionC.MacroCircuitLift.points,List.getElem?_map]
      cases hk : SectionC.MacroCircuitData.pointRegisters[k]? with
      | none => trivial
      | some r =>
        exact idx3_expression3 hlen (List.mem_append_left _ (List.mem_of_getElem? hk))
    simp only [S0,sPoints0,SectionC.MacroStores.initial,SectionC.MacroStores.initialPoints]
    split
    · exact key v
    · split
      · exact key _
      · trivial
  · apply sTable_rel
    apply ListRel.of_getElem
    · simp [sCells0,SectionC.MacroStores.seedCells,SectionC.MacroStores.baseCells,
        SectionC.MacroCircuitLift.normals]
    · intro i h1 h2
      simp only [sCells0,SectionC.MacroStores.seedCells,SectionC.MacroStores.baseCells,
        SectionC.MacroCircuitLift.normals,List.getElem_map,List.getElem_zip,
        SectionC.FaceRenaming.renameCell]
      refine ⟨trivial,?_⟩
      have hi : i<SectionC.MacroCircuitData.normalRegisters.length := by
        simp [sCells0] at h2; omega
      exact idx3_expression3 hlen (List.mem_append_right _ (List.getElem_mem hi))

end ConvexUnfolding.SectionI.Reg

module

public import ConvexUnfolding.Nets.Registered.Relabel
public import ConvexUnfolding.Nets.Registered.SourceBlocks
public import ConvexUnfolding.Nets.Body.FixedBridge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The input-independent SSA program of `construct`, functional form

Module `ConvexUnfolding.Nets.Registered.ConstructFun`.

The program and the facet registers are assembled from **constants** and three pieces of input data:
the 887 reliefs, the gradient list `g :: gs` of the source fan, and nothing else:
* `fullProg relief g gs = program ++ emitR ((range 887).map relief) baseBlocks ++ srcProg histLen g gs`;
* `fullRegs m = splice fixedRegs (srcRegs histLen r0R r1R r2R m)` with `m = gs.length`.

`baseBlocks`, `fixedRegs`, `histLen`, `relReg`, `regRes`, `finRes`, `Lb` and the macro registers
`r0R r1R r2R` are Lean constants; nothing here is evaluated by the kernel.

Proved:
* `listRel_splice` (and `take`/`drop`/`append` helpers);
* `histLen_eq`: the length of the history program does not depend on the reliefs;
* **`construct_fun`**: for every valid word, `L`, `xi` and `o = referenceOf Con.relief x L xi`,
  `run [] (fullProg (Con.relief N T xi) g gs) = some nodes` and
  `ListRel (FacetIdx nodes) (fullRegs gs.length) o.facets`, where `g`, `gs` are the actual source
  gradients of `(srcT x, L, srcWeights x, initialBits)`. No side condition remains (item 3 is used).
* `circuitsRep_of`: a word whose instruction words are `InstrRep`-related to a program and whose facet
  words are value-related (`FWRep`) to `FacetIdx` register quadruples satisfies `CircuitsRep`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionI.Interface
open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.SourceFanGeometry (Gradient)
open ConvexUnfolding.SectionC.PairedHistory (Cell)

/-! ## ListRel helpers -/

theorem lr_length {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, ListRel R as bs → as.length=bs.length
  | _,_,.nil => rfl
  | _,_,.cons _ t => by simp [lr_length t]

theorem lr_append' {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β} {cs : List α} {ds : List β},
    ListRel R as bs → ListRel R cs ds → ListRel R (as++cs) (bs++ds)
  | _,_,_,_,.nil,h => h
  | _,_,_,_,.cons h t,h' => .cons h (lr_append' t h')

theorem lr_take {α β : Type} {R : α → β → Prop} : ∀ (k : Nat) {as : List α} {bs : List β},
    ListRel R as bs → ListRel R (as.take k) (bs.take k)
  | 0,_,_,_ => by simpa using (ListRel.nil : ListRel R [] [])
  | _+1,_,_,.nil => .nil
  | k+1,_,_,.cons h t => .cons h (lr_take k t)

theorem lr_drop {α β : Type} {R : α → β → Prop} : ∀ (k : Nat) {as : List α} {bs : List β},
    ListRel R as bs → ListRel R (as.drop k) (bs.drop k)
  | 0,_,_,h => h
  | _+1,_,_,.nil => .nil
  | k+1,_,_,.cons _ t => lr_drop k t

theorem listRel_splice {α β : Type} {R : α → β → Prop} {a c : List α} {b d : List β}
    (h1 : ListRel R a b) (h2 : ListRel R c d) :
    ListRel R (SectionD.SourceReferenceSplice.splice a c) (SectionD.SourceReferenceSplice.splice b d) :=
  lr_append' (lr_append' (lr_append' (lr_take 1 h2) (lr_take 561 (lr_drop 1 h1))) (lr_drop 1 h2)) (lr_drop 562 h1)

/-! ## Constants -/

def r0R : R3 := SectionC.MacroCircuitData.pointRegisters.getD 0 (0,0,0)
def r1R : R3 := SectionC.MacroCircuitData.pointRegisters.getD 1 (0,0,0)
def r2R : R3 := SectionC.MacroCircuitData.pointRegisters.getD 2 (0,0,0)

def fixedRegs : List (R3 × R3 × R3 × R3) := fixedRegsOpt.getD []

/-- Length of the macro prefix plus the fixed history (constant). -/
def histLen : Nat :=
  (SectionC.MacroCircuitData.program++
    emitR ((List.range SectionC.FixedGuardData.plan.length).map fun _ => 0) baseBlocks).length

theorem histLen_eq (relief : Nat → Rat) :
    (SectionC.MacroCircuitData.program++
      emitR ((List.range SectionC.FixedGuardData.plan.length).map relief) baseBlocks).length=histLen := by
  unfold histLen
  simp only [List.length_append]
  rw [emitR_length_eq ((List.range SectionC.FixedGuardData.plan.length).map relief)
    ((List.range SectionC.FixedGuardData.plan.length).map fun _ => 0) baseBlocks (by simp)]

def fullProg (relief : Nat → Rat) (g : Gradient) (gs : List Gradient) : List Instruction :=
  SectionC.MacroCircuitData.program++
    emitR ((List.range SectionC.FixedGuardData.plan.length).map relief) baseBlocks++srcProg histLen g gs

def fullRegs (m : Nat) : List (R3 × R3 × R3 × R3) :=
  SectionD.SourceReferenceSplice.splice fixedRegs (srcRegs histLen r0R r1R r2R m)

/-! ## The actual data -/

def actSamples (x : W) (L : Nat) : List SectionC.SourceReferenceGradients.Sample :=
  SectionC.SourceConstructor.sourceHeights (srcT x) L (srcWeights x)
    (SectionC.SourceFinitePrecision.initialBits (srcT x) (srcWeights x).length L)

def actG (x : W) (L : Nat) : Gradient :=
  SectionC.SourceReferenceGradients.firstGradient (SectionC.SourcePlacement.rootY,0) (actSamples x L)

def actGs (x : W) (L : Nat) : List Gradient :=
  SectionC.SourceReferenceGradients.tailGradients (SectionC.SourcePlacement.rootY,0) (actSamples x L)

theorem macro_root_idx {env : List Node}
    (henv : SectionC.CircuitProgram.run [] SectionC.MacroCircuitData.program=some env) (i : Nat) (hi : i<3) :
    Idx3 env (SectionC.MacroCircuitData.pointRegisters.getD i (0,0,0))
      ((SectionC.MacroCircuitLift.points env)[i]?.getD SectionC.MacroCircuitLift.zeroPoint) := by
  have hlen : i<SectionC.MacroCircuitData.pointRegisters.length := by
    have : 3≤SectionC.MacroCircuitData.pointRegisters.length := by decide
    omega
  have hm : SectionC.MacroCircuitData.pointRegisters[i]∈
      SectionC.MacroCircuitData.pointRegisters++SectionC.MacroCircuitData.normalRegisters :=
    List.mem_append_left _ (List.getElem_mem hlen)
  have h := idx3_expression3 (env_length henv) hm
  simp only [SectionC.MacroCircuitLift.points,List.getElem?_map,List.getElem?_eq_getElem hlen,Option.map_some,
    Option.getD_some,List.getD_eq_getElem?_getD]
  exact h

/-- **The functional SSA construct**: the program `fullProg` and the registers `fullRegs` represent the
actual reference facets. -/
theorem construct_fun (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : SectionD.BinarySourceAssembly.Output)
    (hr : referenceOf Con.relief x L xi=some o) :
    ∃ nodes, SectionC.CircuitProgram.run [] (fullProg (Con.relief (srcN x) (srcT x) xi) (actG x L) (actGs x L))=
        some nodes ∧ ListRel (FacetIdx nodes) (fullRegs (actGs x L).length) o.facets := by
  obtain ⟨p,hp,_,_,_,henv,hhist,_,_⟩ := Con.construct_spec x src hx L xi
  have e : p=o := Con.output_unique _ _ _ p o hp hr
  subst e
  obtain ⟨_,hT,hN,hW,hN0,hw,hs,hT0,_⟩ := Con.source_link x src hx L xi p hr
  obtain ⟨cs,hlen,_,_,hl,hframe,hsplice⟩ := Con.reference_decomposition x src hx L xi p hr
  -- the shadow history
  have h0 := shadowInit_rel (srcN x) henv
  obtain ⟨S1,nodes1,hS1,hrel1⟩ := sHistoryR_rel _ h0 hhist (histAnn_of_good _ _ (fixed_keyedGood _ henv _ _))
  obtain ⟨hprog,hfix⟩ := hist_structure (srcN x) _ S1 hS1
  -- fixed facets
  have hfr := SectionC.ReorderedEmission.reorder_frame p.fixedState cs hlen SectionC.ReferenceOrderChecks.forward
    SectionC.ReferenceEmission.turn hframe
  have hread := SectionC.HistoryAssociation.readFaces_of_frame _ _ hfr
  have hlab : (SectionC.ReferenceEmission.referenceCells cs hlen).map Cell.labels=
      SectionD.SourceReferenceSplice.fixedLabels (srcN x) :=
    SectionC.ReferenceEmission.referenceCells_labels (srcN x) cs hlen hl
  change SectionC.KeyedInterpreter.readFaces p.fixedState
    ((SectionC.ReferenceEmission.referenceCells cs hlen).map Cell.labels)=_ at hread
  rw [hlab] at hread
  obtain ⟨rs,hrs,hrsrel⟩ := sReadFaces_rel hrel1 _ _ hread
  have hfx : fixedRegs=rs := by unfold fixedRegs; rw [← hfix,hrs]; rfl
  -- source facets
  obtain ⟨hrun1,hcor1,_,_⟩ := hrel1
  have hlen1 : nodes1.length=histLen := by
    rw [run_length _ _ _ hrun1,hprog]; simp only [List.length_nil,Nat.zero_add]; exact histLen_eq _
  have hpre : ∃ rest, nodes1=p.environment++rest := by
    rw [hprog,run_append,henv,Option.bind_some] at hrun1
    exact run_extends _ _ _ hrun1
  obtain ⟨rest,hrest⟩ := hpre
  have i0 := (macro_root_idx henv 0 (by decide)).extend rest
  have i1 := (macro_root_idx henv 1 (by decide)).extend rest
  have i2 := (macro_root_idx henv 2 (by decide)).extend rest
  rw [← hrest] at i0 i1 i2
  have hord := actual_reference_order p.compiled.target L p.compiled.weights hN0 hT0 hw hs
  rw [hT,hW] at hord
  obtain ⟨new,hrun2,_,hsrc⟩ := src_rel _ _ r0R r1R (actGs x L) SectionC.SourcePlacement.rootY (actG x L) _ r2R nodes1
    hcor1 i0 i1 i2 hord
  rw [hlen1] at hrun2 hsrc
  refine ⟨nodes1++new,?_,?_⟩
  · unfold fullProg
    rw [run_append,← hprog,hrun1,Option.bind_some]
    exact hrun2
  · rw [hsplice]
    unfold fullRegs
    rw [hfx]
    apply listRel_splice (ListRel.mono (fun a b h => ⟨h.1.extend new,h.2.1.extend new,h.2.2.1.extend new,
      h.2.2.2.extend new⟩) hrsrel)
    have hms : SectionC.SourceRootedFan.macroSourceFan p.environment p.compiled.target L p.compiled.weights
        (SectionC.SourceFinitePrecision.initialBits p.compiled.target p.compiled.weights.length L)=
        SectionC.SourceRootedFan.rootedFan (SectionC.SourceRootAdapter.macroRoot0 p.environment)
          (SectionC.SourceRootAdapter.macroRoot1 p.environment) (SectionC.SourceRootAdapter.macroRoot2 p.environment)
          (actG x L) (actGs x L) := by
      unfold SectionC.SourceRootedFan.macroSourceFan actG actGs actSamples; rw [hT,hW]
    rw [hms]
    exact hsrc

/-! ## From registers to a circuit-body word -/

/-- Value-level facet word of a register quadruple. -/
def PWRep (w : W) (r : R3) : Prop :=
  ∃ a b c, w=pairWords a (pairWords b c) ∧ value a=r.1 ∧ value b=r.2.1 ∧ value c=r.2.2

def FWRep (w : W) (r : R3 × R3 × R3 × R3) : Prop :=
  ∃ a b c d, w=pairWords a (pairWords b (pairWords c d)) ∧ PWRep a r.1 ∧ PWRep b r.2.1 ∧ PWRep c r.2.2.1 ∧
    PWRep d r.2.2.2

theorem pointRep_of {nodes : List Node} {w : W} {r : R3} {e : E3} (hw : PWRep w r) (h : Idx3 nodes r e) :
    PointRep nodes w e := by
  obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := hw
  refine ⟨a,b,c,rfl,?_,?_,?_⟩
  · unfold IdxRep; rw [ha]; exact h.1
  · unfold IdxRep; rw [hb]; exact h.2.1
  · unfold IdxRep; rw [hc]; exact h.2.2

theorem facetRep_of {nodes : List Node} {w : W} {r : R3 × R3 × R3 × R3} {f : EFacet} (hw : FWRep w r)
    (h : FacetIdx nodes r f) : FacetRep nodes w f := by
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := hw
  exact ⟨a,b,c,d,rfl,pointRep_of ha h.1,pointRep_of hb h.2.1,pointRep_of hc h.2.2.1,pointRep_of hd h.2.2.2⟩

theorem fwRep_facetWordOf (r : R3 × R3 × R3 × R3) : FWRep (facetWordOf r) r :=
  ⟨_,_,_,_,rfl,⟨_,_,_,rfl,natBits_value _,natBits_value _,natBits_value _⟩,
    ⟨_,_,_,rfl,natBits_value _,natBits_value _,natBits_value _⟩,
    ⟨_,_,_,rfl,natBits_value _,natBits_value _,natBits_value _⟩,
    ⟨_,_,_,rfl,natBits_value _,natBits_value _,natBits_value _⟩⟩

theorem lr_trans_facet {nodes : List Node} : ∀ {ws : List W} {rs : List (R3 × R3 × R3 × R3)} {fs : List EFacet},
    ListRel FWRep ws rs → ListRel (FacetIdx nodes) rs fs → ListRel (FacetRep nodes) ws fs
  | _,_,_,.nil,.nil => .nil
  | _,_,_,.cons h t,.cons h' t' => .cons (facetRep_of h h') (lr_trans_facet t t')

theorem circuitsRep_of {ws : List W} {p : List Instruction} {nodes : List Node} {fws : List W}
    {rs : List (R3 × R3 × R3 × R3)} {fs : List EFacet} (hp : ListRel InstrRep ws p)
    (hrun : SectionC.CircuitProgram.run [] p=some nodes) (hf : ListRel FWRep fws rs)
    (hr : ListRel (FacetIdx nodes) rs fs) : CircuitsRep (pairWords (encodeList ws) (encodeList fws)) nodes fs :=
  ⟨p,encodeList ws,fws,rfl,⟨ws,rfl,hp⟩,hrun,lr_trans_facet hf hr⟩

end ConvexUnfolding.SectionI.Reg

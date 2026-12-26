module

public import ConvexUnfolding.Nets.Registered.ShadowAnn
public import ConvexUnfolding.Polyhedron.Generator.FixedAssociation
public import ConvexUnfolding.Polyhedron.MacroRawStellarConstruction
public import ConvexUnfolding.Polyhedron.Source.SourceRootedFan
public import ConvexUnfolding.Polyhedron.Source.SourceReferenceCurvature
public import ConvexUnfolding.Polyhedron.Source.SourceMomentBounds
public import ConvexUnfolding.Polyhedron.Source.SourceHeightCompiler
public import ConvexUnfolding.Polyhedron.Source.SourceFanJets

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The `annotate` side conditions of the actual construction (item 3, closed)

Module `ConvexUnfolding.Nets.Registered.AnnProof`.

Proved:
* `rotate_good`: cyclic rotation preserves `EFacet.Good`;
* `keyedGood_of_paired`: along any paired (label + payload) history whose cells are `Good` and whose
  births are `Valid`, the keyed interpreter reads only `Good` parents (`KeyedGood`). The proof
  follows the inherited `HistoryAssociation.history_refines` (same invariants `Frame`, `Simple`,
  `Distinct`, `PointDomain`, fresh vertices) and adds goodness, using `LookupAssociation.step_refines`,
  `DictionaryAlgebra.readFacet_rotates` and `LiteralStellarHistory.split_good`;
* `fixed_keyedGood`: `KeyedGood (MacroStores.initial env n) (fixedOperations n relief)` for the actual
  macro environment (`run [] program = some env`), every `n` and every relief;
* `rows_safe`: `ReferenceOrder y g gs` makes every source point row and normal row `Safe`;
* `actual_reference_order`: the actual source gradients satisfy `ReferenceOrder rootY` (inherited
  `curvature_reference_order`, `actual_heights_order`, `source_curvatures_positive`);
* **`constructAnn_holds`**: for every valid word, `L`, `xi` and `o = referenceOf Con.relief x L xi`,
  `ConstructAnn o (srcN x) (Con.relief (srcN x) (srcT x) xi) L`;
* **`shadow_construct'`**: `shadow_construct` without the annotation hypothesis.

Nothing else is claimed; in particular no registered program is built here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionC.ExprSafety (E3 Safe)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)
open ConvexUnfolding.SectionC.CyclicHistory (Turn rotate cycle)
open ConvexUnfolding.SectionC.KeyedInterpreter (State Operation step readFacet)
open ConvexUnfolding.SectionC.LookupAssociation (Frame PointDomain)
open ConvexUnfolding.SectionC.LabelTopology (Simple Distinct)
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.SourceFanGeometry (Gradient)

theorem cycle_good' (f : EFacet) (hf : f.Good) : (cycle f).Good :=
  ⟨⟨hf.1.2.1,hf.1.2.2.1,hf.1.1,hf.1.2.2.2⟩,SectionC.StellarHistoryJet.cycle_good f.jet hf.2⟩

theorem rotate_good (r : Turn) (f : EFacet) (hf : f.Good) : (rotate r f).Good := by
  cases r with
  | stay => exact hf
  | once => exact cycle_good' f hf
  | twice => exact cycle_good' _ (cycle_good' f hf)

/-- Goodness is carried along the paired history and read by the keyed interpreter. -/
theorem keyedGood_of_paired : ∀ (os : List Operation) (state : State) (cs out : List Cell) (seen : List Nat),
    Frame state cs → Simple cs → Distinct cs → PointDomain state seen →
    (seen++os.map (fun o => o.address.vertex)).Nodup →
    SectionC.PairedHistory.history cs os=some out → (∀ c, c∈cs → c.facet.Good) →
    (∀ o, o∈os → o.birth.Valid) → KeyedGood state os := by
  intro os
  induction os with
  | nil => intros; trivial
  | cons o os ih =>
    intro state cs out seen hf hs hu hd ha ho hg hb
    unfold SectionC.PairedHistory.history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have ha' : (seen++o.address.vertex::os.map (fun o => o.address.vertex)).Nodup := ha
    have hvnot : o.address.vertex∉seen := by
      intro hv
      have hcross := (List.pairwise_append.mp ha').2.2
      exact hcross o.address.vertex hv o.address.vertex (by simp) rfl
    have hvnone := (hd o.address.vertex).mpr hvnot
    obtain ⟨next,hn,hf',hs',hu'⟩ :=
      SectionC.LookupAssociation.step_refines state cs mid o hf hs hu hvnone hm
    have hd' := SectionC.LookupAssociation.step_domain state next o seen hn hd
    have hat : ((seen++[o.address.vertex])++os.map (fun o => o.address.vertex)).Nodup := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using ha'
    have hm' := hm
    unfold SectionC.PairedHistory.step at hm'
    obtain ⟨c,hget,hm'⟩ := Option.bind_eq_some_iff.mp hm'
    split at hm'
    next he =>
      have hcg : c.facet.Good := hg c (List.mem_of_getElem? hget)
      have hread : readFacet state o.address.parent=some (rotate o.address.turn c.facet) := by
        rw [← he]
        exact SectionC.DictionaryAlgebra.readFacet_rotates state c.labels c.facet o.address.turn hf.1
          (hf.2 c (List.mem_of_getElem? hget))
      have hrg := rotate_good o.address.turn c.facet hcg
      refine ⟨?_,hb o (by simp),?_⟩
      · intro p0 p1 p2 n h0 h1 h2 hn'
        have hr : readFacet state o.address.parent=some ⟨p0,p1,p2,n⟩ := by
          simp [readFacet,h0,h1,h2,hn']
        rw [hread] at hr
        rw [← Option.some.inj hr]
        exact hrg
      · intro st' hst'
        have e : st'=next := Option.some.inj (hst'.symm.trans hn)
        subst e
        have hmid : ∀ d, d∈mid → d.facet.Good := by
          cases Option.some.inj hm'
          intro d hdm
          simp only [List.mem_append] at hdm
          rcases hdm with (hl|hmid)|hr
          · exact hg d (List.mem_of_mem_take hl)
          · have hdf : d.facet∈(SectionC.PairedHistory.children o.address.parent o.address.vertex
                (rotate o.address.turn c.facet) o.birth).map Cell.facet := List.mem_map_of_mem hmid
            rw [SectionC.PairedHistory.children_facets] at hdf
            exact SectionC.LiteralStellarHistory.split_good _ _ hrg (hb o (by simp)) _ hdf
          · exact hg d (List.mem_of_mem_drop hr)
        exact ih st' mid out (seen++[o.address.vertex]) hf' hs' hu' hd' hat ho hmid
          (fun o' ho' => hb o' (by simp [ho']))
    next => contradiction

/-- `KeyedGood` along the actual fixed history (every source size, every relief). -/
theorem fixed_keyedGood (env : List SectionC.CircuitProgram.Node)
    (henv : SectionC.CircuitProgram.run [] SectionC.MacroCircuitData.program=some env)
    (n : Nat) (relief : Nat → Rat) :
    KeyedGood (SectionC.MacroStores.initial env n) (SectionC.FixedAssociation.fixedOperations n relief) := by
  obtain ⟨out,ho,_⟩ := SectionC.FixedAssociation.fixed_paired_execution env n relief
  obtain ⟨env',hr',_,hor⟩ := SectionC.MacroRawStellarConstruction.macro_execution
  have e : env'=env := Option.some.inj (hr'.symm.trans henv)
  subst e
  apply keyedGood_of_paired _ _ _ out _ (SectionC.MacroStores.initial_frame env' n)
    (SectionC.MacroStores.seed_simple env' n) (SectionC.MacroStores.seed_distinct env' n)
    (SectionC.MacroStores.initial_domain env' n) (SectionC.FixedAssociation.fixed_operations_fresh n relief) ho
  · intro c hc
    have hm : c.facet∈(SectionC.MacroStores.seedCells env' n).map Cell.facet := List.mem_map_of_mem hc
    rw [SectionC.MacroStores.seed_facets] at hm
    exact (hor c.facet hm).1
  · intro o hmem
    have ha : o.action∈SectionC.FixedGuardData.fixedActions relief := by
      rw [← SectionC.FixedAssociation.fixed_operations_actions n relief]
      exact List.mem_map_of_mem hmem
    exact SectionC.StellarOrientation.positive_valid _ (SectionC.FixedGuardData.fixed_actions_positive relief _ ha)

/-! ## Source rows -/

theorem ann3_of_safe {e : E3} (h : e.Safe) : Ann3 e :=
  ⟨isSome_of_safe h.1,isSome_of_safe h.2.1,isSome_of_safe h.2.2⟩

theorem normalRows_safe : ∀ (gs : List Gradient) (previous next : Nat) (g : Gradient),
    ∀ s, s∈SectionD.SourceRows.normalRows previous next g gs → s.2.Safe := by
  intro gs
  induction gs with
  | nil =>
    intro previous next g s hs
    simp only [SectionD.SourceRows.normalRows,List.mem_singleton] at hs
    subst hs; exact SectionC.SourcePlaneJets.normal_safe _ _
  | cons h hs ih =>
    intro previous next g s hm
    simp only [SectionD.SourceRows.normalRows,List.mem_cons] at hm
    rcases hm with rfl|rfl|hm
    · exact SectionC.SourcePlaneJets.normal_safe _ _
    · exact SectionC.SourceFanJets.reflectX_safe _ (SectionC.SourcePlaneJets.normal_safe _ _)
    · exact ih _ _ _ s hm

theorem pointRows_safe : ∀ (gs : List Gradient) (y : Rat) (next : Nat) (g : Gradient),
    SectionC.SourceFanJets.ReferenceOrder y g gs →
    ∀ s, s∈SectionD.SourceRows.pointRows next g gs → s.2.Safe := by
  intro gs
  induction gs with
  | nil => intro _ _ _ _ s hs; simp [SectionD.SourceRows.pointRows] at hs
  | cons h hs ih =>
    intro y next g ho s hm
    simp only [SectionD.SourceRows.pointRows,List.mem_cons] at hm
    rcases hm with rfl|hm
    · exact SectionC.SourcePlaneJets.sourcePoint_safe _ _ _ _ ho.1
    · exact ih _ _ _ ho.2.2 s hm

/-- The actual source gradients are in reference order. -/
theorem actual_reference_order (T L : Nat) (weights : List Nat) (hN : 0<weights.length) (hT : 0<T)
    (hw : ∀ w, w∈weights → 0<w) (hs : weights.sum=3*T) :
    let bits := SectionC.SourceFinitePrecision.initialBits T weights.length L
    SectionC.SourceFanJets.ReferenceOrder SectionC.SourcePlacement.rootY
      (SectionC.SourceReferenceGradients.firstGradient (SectionC.SourcePlacement.rootY,0)
        (SectionC.SourceConstructor.sourceHeights T L weights bits))
      (SectionC.SourceReferenceGradients.tailGradients (SectionC.SourcePlacement.rootY,0)
        (SectionC.SourceConstructor.sourceHeights T L weights bits)) :=
  SectionC.SourceReferenceCurvature.curvature_reference_order (SectionC.SourcePlacement.rootY,0) _
    (SectionC.SourceRootedFan.actual_heights_order T L weights hN hT _)
    (SectionC.SourceHeightCompiler.heightSamples_positive_curvatures (SectionC.SourcePlacement.rootY,0) _
      (SectionC.SourceMomentBounds.source_curvatures_positive T L weights hN hT hw hs))

/-- **The `annotate` side conditions hold for the actual construction.** -/
theorem constructAnn_holds (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : SectionD.BinarySourceAssembly.Output)
    (hr : referenceOf Con.relief x L xi=some o) :
    ConstructAnn o (srcN x) (Con.relief (srcN x) (srcT x) xi) L := by
  obtain ⟨p,hp,_,_,_,henv,_,_,_⟩ := Con.construct_spec x src hx L xi
  have e : p=o := Con.output_unique _ _ _ p o hp hr
  subst e
  obtain ⟨_,_,_,_,hN,hw,hs,hT,_⟩ := Con.source_link x src hx L xi p hr
  have hord := actual_reference_order p.compiled.target L p.compiled.weights hN hT hw hs
  refine ⟨histAnn_of_good _ _ (fixed_keyedGood _ henv _ _),?_,?_⟩
  · exact fun s hs => ann3_of_safe (pointRows_safe _ _ _ _ hord s hs)
  · exact fun s hs => ann3_of_safe (normalRows_safe _ _ _ _ s hs)

/-- **`shadow_construct` with every side condition discharged.** -/
theorem shadow_construct' (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : SectionD.BinarySourceAssembly.Output)
    (hr : referenceOf Con.relief x L xi=some o) :
    ∃ S rs nodes, sConstructState (srcN x) (Con.relief (srcN x) (srcT x) xi) o.compiled.target L
        o.compiled.weights (SectionC.SourceFinitePrecision.initialBits o.compiled.target
          o.compiled.weights.length L)=some S ∧
      sReadFaces S (Con.facetLabels o)=some rs ∧
      CircuitsRep (circuitWordOf S rs) nodes o.facets :=
  shadow_construct x src hx L xi o hr (constructAnn_holds x src hx L xi o hr)

end ConvexUnfolding.SectionI.Reg

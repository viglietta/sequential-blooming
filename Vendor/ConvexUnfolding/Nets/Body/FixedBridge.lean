module

public import ConvexUnfolding.Nets.Body.Spec
public import ConvexUnfolding.Nets.FixedSupport.InterfaceBridge
public import ConvexUnfolding.Polyhedron.Generator.FixedAssociation
public import ConvexUnfolding.Polyhedron.Generator.ReferenceEmission
public import ConvexUnfolding.Polyhedron.Source.SourceReferenceSplice

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Keyed-to-cyclic bridge: the actual reference is the splice of F's fixed output and the source fan

Module `ConvexUnfolding.Nets.Body.FixedBridge`, namespace `ConvexUnfolding.SectionI.Con`.

For every valid source word, every compression `L` and parameter `xi`, with
`o = referenceOf relief x L xi` (`construct_spec`):

* `reference_decomposition`: there are cells `cs` (the inherited `FixedAssociation.fixed_keyed_association`
  cells) with
  - `CyclicHistory.history (MacroCircuitLift.facets o.environment) (fixedActions (relief N T xi)) = some (cs.map Cell.facet)`
,
  - `cs.map Cell.labels = labels14.map (mapLabels (sourceShift N))`, `Frame o.fixedState cs`, `cs.length = 1798`,
  - `o.facets = splice ((referenceCells cs _).map Cell.facet) (macroSourceFan o.environment Ts L w (initialBits Ts N L))`
    with `Ts = o.compiled.target = srcT x`, `w = o.compiled.weights`;
* `mem_referenceCells_facet`: every reference-order fixed facet is a cyclic rotation `rotate t f` of a facet
  `f ∈ cs.map Cell.facet` (same plane, same corner set);
* `actual_fixed_supports` (for `0 ≤ xi ≤ 1`): `FixedSupports (cs.map Cell.facet)` (F's
  `fixed_supports_of_reliefSpec` with S's `relief_spec`) and F's `fixed_source_cross_supports` for the
  actual source data (`Ts`, `L`, `w`) of the same construction, box target `T = srcT x = Ts`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.KeyedInterpreter
open ConvexUnfolding.SectionC.HistoryPlan ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.FixedGuardData ConvexUnfolding.SectionC.LookupAssociation
open ConvexUnfolding.SectionC.ReorderedEmission ConvexUnfolding.SectionC.ReferenceEmission
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionD.SourceReferenceSplice (splice fullLabels splice_reads)
open ConvexUnfolding.SectionC.SourceRootedFan (macroSourceFan)
open ConvexUnfolding.SectionC.ReferenceOrderChecks (forward)
open ConvexUnfolding.SectionI.FixedSupportCompletion
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

theorem readFaces_det (st : State) (ls : List Labels) (a b : List EFacet)
    (ha : readFaces st ls=some a) (hb : readFaces st ls=some b) : a=b :=
  Option.some.inj (ha.symm.trans hb)

/-- **Keyed-to-cyclic bridge** for the actual reference. -/
theorem reference_decomposition (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : Output) (h : Interface.referenceOf relief x L xi=some o) :
    ∃ cs : List Cell, ∃ hlen : cs.length=1798,
      CircuitProgram.run [] MacroCircuitData.program=some o.environment ∧
      CyclicHistory.history (MacroCircuitLift.facets o.environment)
        (fixedActions (relief (srcN x) (srcT x) xi))=some (cs.map Cell.facet) ∧
      cs.map Cell.labels=labels14.map (mapLabels (sourceShift (srcN x))) ∧
      Frame o.fixedState cs ∧
      o.facets=splice ((referenceCells cs hlen).map Cell.facet)
        (macroSourceFan o.environment o.compiled.target L o.compiled.weights
          (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length L)) := by
  obtain ⟨p,hp,_,hn,_,hrun,hkey,hread,_⟩ := construct_spec x src hx L xi
  have e := output_unique _ _ _ o p h hp
  subst e
  have hwl : o.compiled.weights.length=srcN x := hn
  obtain ⟨cs,last,_,hkey',hl,hcyc,_,hframe,_,_,_⟩ :=
    FixedAssociation.fixed_keyed_association o.environment o.compiled.weights.length
      (relief (srcN x) (srcT x) xi)
  have hkey2 : KeyedInterpreter.history (MacroStores.initial o.environment o.compiled.weights.length)
      (FixedAssociation.fixedOperations o.compiled.weights.length (relief (srcN x) (srcT x) xi))=
        some o.fixedState := by rw [hwl]; exact hkey
  have hlast : last=o.fixedState := Option.some.inj (hkey'.symm.trans hkey2)
  subst hlast
  have hlen : cs.length=1798 := by
    have h2 := congrArg List.length hl
    simpa only [List.length_map,FixedGuardData.final_face_count] using h2
  have hN : 0<o.compiled.weights.length := (source_link x src hx L xi o hp).2.2.2.2.1
  have hsp := splice_reads o.environment o.compiled.target L o.compiled.weights
    (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length L)
    (relief (srcN x) (srcT x) xi) cs _ hlen hkey' hl hframe hN
  refine ⟨cs,hlen,hrun,hcyc,by rw [hl,hwl],hframe,?_⟩
  exact readFaces_det _ _ _ _ hread hsp

/-- Generic form: every facet of a reordered cell list is a rotation of an original facet. -/
theorem mem_reorder_facet {N : Nat} (cs : List Cell) (hlen : cs.length=N) (fw : Fin N → Fin N)
    (tn : Fin N → Turn) (g : EFacet) (hg : g∈(reorder cs hlen fw tn).map Cell.facet) :
    ∃ t f, f∈cs.map Cell.facet ∧ g=rotate t f := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
  simp only [reorder,List.mem_ofFn] at hc
  obtain ⟨i,rfl⟩ := hc
  exact ⟨tn i,(cellAt cs hlen (fw i)).facet,List.mem_map_of_mem (cellAt_mem cs hlen (fw i)),rfl⟩

/-- Every reference-order fixed facet is a rotation of a cyclic-history facet. -/
theorem mem_referenceCells_facet (cs : List Cell) (hlen : cs.length=1798) (g : EFacet)
    (hg : g∈(referenceCells cs hlen).map Cell.facet) :
    ∃ t f, f∈cs.map Cell.facet ∧ g=rotate t f :=
  mem_reorder_facet cs hlen forward turn g hg

/-- **Fixed supports for the actual reference** (F's theorems instantiated at the construction). -/
theorem actual_fixed_supports (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1) (o : Output)
    (h : Interface.referenceOf relief x L xi=some o) :
    ∃ cs : List Cell, ∃ hlen : cs.length=1798,
      CyclicHistory.history (MacroCircuitLift.facets o.environment)
        (fixedActions (relief (srcN x) (srcT x) xi))=some (cs.map Cell.facet) ∧
      Frame o.fixedState cs ∧
      o.facets=splice ((referenceCells cs hlen).map Cell.facet)
        (macroSourceFan o.environment o.compiled.target L o.compiled.weights
          (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length L)) ∧
      FixedSupports (cs.map Cell.facet) ∧
      (∀ (i : Nat) (f : EFacet), (cs.map Cell.facet)[i]?=some f → 1≤i →
        ∀ q, q∈SourceConstructor.sourceHeights o.compiled.target L o.compiled.weights
            (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length L) →
          SourceFanReferenceSupport.signedSide (f.value 0) (SourceReferenceGradients.samplePoint q)<0) ∧
      (∀ p, p∈fixedPoints (cs.map Cell.facet) →
        ∀ sf, sf∈macroSourceFan o.environment o.compiled.target L o.compiled.weights
            (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length L) →
          SourceFanReferenceSupport.signedSide (sf.value 0) p≤0 ∧
          (SourceFanReferenceSupport.signedSide (sf.value 0) p=0 ↔
            p=(sf.value 0).p0 ∨ p=(sf.value 0).p1 ∨ p=(sf.value 0).p2)) := by
  obtain ⟨cs,hlen,hrun,hcyc,_,hframe,hsplice⟩ := reference_decomposition x src hx L xi o h
  have hsup := fixed_supports_of_reliefSpec o.environment hrun relief relief_spec x src hx xi hxi0 hxi1 _ hcyc
  obtain ⟨t0,t1,t2,eps,hT,h0lo,h0hi,h1lo,h1hi,h2lo,h2hi,he0,he1,_,_,hrel⟩ :=
    relief_spec x src hx xi hxi0 hxi1
  have hcyc' := hcyc
  rw [hrel] at hcyc'
  obtain ⟨_,htgt,_,_,hN,hw,hs,hTs,_⟩ := source_link x src hx L xi o h
  have hcross := fixed_source_cross_supports o.environment hrun (srcT x : Rat) t0 t1 t2 eps xi hT
    h0lo h0hi h1lo h1hi h2lo h2hi he0 he1 hxi0 hxi1 _ hcyc' o.compiled.target L o.compiled.weights
    hN hTs hw hs
  exact ⟨cs,hlen,hcyc,hframe,hsplice,hsup,hcross.1,hcross.2⟩

end ConvexUnfolding.SectionI.Con

module

public import ConvexUnfolding.Nets.Registered.ShadowInit
public import ConvexUnfolding.Nets.Body.Spec

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The functional SSA construct and its `CircuitsRep`

Module `ConvexUnfolding.Nets.Registered.ShadowConstruct`.

`sConstruct` runs the shadow pipeline:
1. it starts from the macro prefix (`S0`);
2. `sHistory` runs the fixed operations;
3. `sOverlay` adds the source rows;
4. `sReadFaces` reads the facet labels;
5. the result is serialized as a circuit-body word (`circuitWordOf`).

Proved:
* `facetWordOf_rep`: register quadruples give `FacetRep` words;
* **`shadow_construct`**: for every valid word, compression `L` and parameter `xi`, with
  `o = referenceOf relief x L xi`, under the `annotate` side conditions (`HistAnn` along the
  fixed history, `Ann3` for every source row), the shadow pipeline succeeds and its word satisfies
  `CircuitsRep (circuitWordOf …) nodes o.facets`.

So the content of `ConstructSpec` is established at the functional level, modulo the `annotate`
side conditions (item 3). What remains for `ConstructSpec` itself is a *registered* program
computing `circuitWordOf` of the shadow pipeline (item 4).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionI.Interface
open Complexity
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.HistoryPlan (Labels)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)

/-! ## Words of register data -/

def pointWordOf (r : R3) : W := pairWords (natBits r.1) (pairWords (natBits r.2.1) (natBits r.2.2))

def facetWordOf (r : R3 × R3 × R3 × R3) : W :=
  pairWords (pointWordOf r.1) (pairWords (pointWordOf r.2.1) (pairWords (pointWordOf r.2.2.1)
    (pointWordOf r.2.2.2)))

theorem pointWordOf_rep {nodes : List Node} {r : R3} {e : SectionC.ExprSafety.E3} (h : Idx3 nodes r e) :
    PointRep nodes (pointWordOf r) e := by
  refine ⟨_,_,_,rfl,?_,?_,?_⟩
  · show IdxRep nodes (natBits r.1) e.x; unfold IdxRep; rw [natBits_value]; exact h.1
  · show IdxRep nodes (natBits r.2.1) e.y; unfold IdxRep; rw [natBits_value]; exact h.2.1
  · show IdxRep nodes (natBits r.2.2) e.z; unfold IdxRep; rw [natBits_value]; exact h.2.2

theorem facetWordOf_rep {nodes : List Node} {r : R3 × R3 × R3 × R3} {f : EFacet} (h : FacetIdx nodes r f) :
    FacetRep nodes (facetWordOf r) f :=
  ⟨_,_,_,_,rfl,pointWordOf_rep h.1,pointWordOf_rep h.2.1,pointWordOf_rep h.2.2.1,pointWordOf_rep h.2.2.2⟩

/-- The circuit-body word of a shadow state and its facet registers. -/
def circuitWordOf (S : SState) (rs : List (R3 × R3 × R3 × R3)) : W :=
  pairWords (progWord S.prog) (encodeList (rs.map facetWordOf))

theorem circuitWordOf_rep {nodes : List Node} {S : SState} {rs : List (R3 × R3 × R3 × R3)}
    {fs : List EFacet} (hrun : SectionC.CircuitProgram.run [] S.prog=some nodes)
    (hrel : ListRel (FacetIdx nodes) rs fs) : CircuitsRep (circuitWordOf S rs) nodes fs := by
  refine ⟨S.prog,progWord S.prog,rs.map facetWordOf,rfl,progWord_rep _,hrun,?_⟩
  clear hrun
  induction hrel with
  | nil => exact ListRel.nil
  | cons h _ ih => exact ListRel.cons (facetWordOf_rep h) ih

/-! ## The shadow pipeline -/

theorem sStep_prog (S S' : SState) (o : SectionC.KeyedInterpreter.Operation) (h : sStep S o=some S') :
    ∃ q, S'.prog=S.prog++q := by
  unfold sStep at h
  obtain ⟨r0,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r1,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r2,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rn,_,h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h]
  exact ⟨_,rfl⟩

theorem sHistory_prog : ∀ (os : List SectionC.KeyedInterpreter.Operation) (S S' : SState),
    sHistory S os=some S' → ∃ q, S'.prog=S.prog++q := by
  intro os
  induction os with
  | nil => intro S S' h; simp [sHistory] at h; subst h; exact ⟨[],by simp⟩
  | cons o os ih =>
    intro S S' h
    unfold sHistory at h
    obtain ⟨S1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q1,hq1⟩ := sStep_prog _ _ _ h1
    obtain ⟨q2,hq2⟩ := ih _ _ h
    exact ⟨q1++q2,by rw [hq2,hq1,List.append_assoc]⟩

/-- The shadow state after the fixed history and the source overlay. -/
def sConstructState (n : Nat) (relief : Nat → Rat) (T L : Nat) (weights : List Nat) (bits : Nat) :
    Option SState := do
  let S1 ← sHistory (S0 n) (SectionC.FixedAssociation.fixedOperations n relief)
  let samples := SectionC.SourceConstructor.sourceHeights T L weights bits
  return sOverlay S1 2 285
    (SectionC.SourceReferenceGradients.firstGradient (SectionC.SourcePlacement.rootY,0) samples)
    (SectionC.SourceReferenceGradients.tailGradients (SectionC.SourcePlacement.rootY,0) samples)

/-- The `annotate` side conditions of the actual construction (item 3, open). -/
def ConstructAnn (o : SectionD.BinarySourceAssembly.Output) (n : Nat) (relief : Nat → Rat) (L : Nat) : Prop :=
  HistAnn (SectionC.MacroStores.initial o.environment n) (SectionC.FixedAssociation.fixedOperations n relief) ∧
  let samples := SectionC.SourceConstructor.sourceHeights o.compiled.target L o.compiled.weights
    (SectionC.SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length L)
  let g := SectionC.SourceReferenceGradients.firstGradient (SectionC.SourcePlacement.rootY,0) samples
  let gs := SectionC.SourceReferenceGradients.tailGradients (SectionC.SourcePlacement.rootY,0) samples
  (∀ s, s∈SectionD.SourceRows.pointRows 285 g gs → Ann3 s.2) ∧
    ∀ s, s∈SectionD.SourceRows.normalRows 2 285 g gs → Ann3 s.2

/-- **The shadow pipeline computes a circuit-body word of the reference facets.** -/
theorem shadow_construct (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : SectionD.BinarySourceAssembly.Output)
    (hr : referenceOf Con.relief x L xi=some o)
    (hann : ConstructAnn o (srcN x) (Con.relief (srcN x) (srcT x) xi) L) :
    ∃ S rs nodes, sConstructState (srcN x) (Con.relief (srcN x) (srcT x) xi) o.compiled.target L
        o.compiled.weights (SectionC.SourceFinitePrecision.initialBits o.compiled.target
          o.compiled.weights.length L)=some S ∧
      sReadFaces S (Con.facetLabels o)=some rs ∧
      CircuitsRep (circuitWordOf S rs) nodes o.facets := by
  obtain ⟨p,hp,_,_,_,henv,hhist,hread,_⟩ := Con.construct_spec x src hx L xi
  have e : p=o := Con.output_unique _ _ _ p o hp hr
  subst e
  obtain ⟨hH,hP,hN⟩ := hann
  have h0 := shadowInit_rel (srcN x) henv
  obtain ⟨S1,n1,hS1,hrel1⟩ := sHistory_rel _ h0 hhist hH
  have hne1 : n1≠[] := by
    obtain ⟨hrun1,_,_,_⟩ := hrel1
    obtain ⟨q,hq⟩ := sHistory_prog _ _ _ hS1
    have hq' : S1.prog=SectionC.MacroCircuitData.program++q := hq
    rw [hq',run_append,henv,Option.bind_some] at hrun1
    obtain ⟨new2,hn2⟩ := run_extends _ _ _ hrun1
    intro h
    rw [h] at hn2
    exact env_ne_nil henv (List.append_eq_nil_iff.mp hn2.symm).1
  obtain ⟨n2,hrel2,_⟩ := sOverlay_rel 2 285 _ _ hrel1 hne1 hP hN
  have hread' := hread
  simp only [Con.pointStore,SectionD.SourceOverlay.macroOverlay] at hread'
  obtain ⟨rs,hrs,hrel⟩ := sReadFaces_rel hrel2 _ _ hread'
  refine ⟨_,rs,n2,?_,hrs,circuitWordOf_rep hrel2.1 hrel⟩
  simp [sConstructState,hS1]

end ConvexUnfolding.SectionI.Reg

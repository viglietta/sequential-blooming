module

public import ConvexUnfolding.Nets.FixedSupport.LabelPoints
public import ConvexUnfolding.Nets.FixedSupport.ComparisonRows
public import ConvexUnfolding.Nets.FixedSupport.FixedSupportStrict

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Theorem A for the actual Lean fixed geometry, with corners identified as points

`fixed_reference_supports`: for the actual macro execution, EVERY point of the
Theorem A box (`1 ≤ T`, `f_i/T ≤ t_i < 1/2`, `0 ≤ ε ≤ 2^-260`, `0 ≤ ξ ≤ 1`) and the
actual inherited fixed output `out` of `CyclicHistory.history` with the box relief
`boxRelief (1/T) t0 t1 t2 ε ξ`, writing `fixedPoints out` for the list of all corner
points (reference parameter) of all 1798 output facets:

1. `out.length = 1798`; `out[0]` is the source-parent facet with corners
   `origin, port, thirdRoot`, all three in `fixedPoints out`;
2. (interface 3, with equality at incidence) every facet `f ∈ out` and every
   `p ∈ fixedPoints out`: `signedSide (f.value 0) p ≤ 0`, with equality **iff**
   `p` is one of the three corner points of `f`; and these three corners are
   pairwise distinct points;
3. (interface 2) every facet `out[i]`, `i ≥ 1`, has the comparison apex strictly
   inside; the roots are weakly inside with equality exactly at its own roots
   (an instance of 2.);
4. (interface 1 and the parent plane) every `p ∈ fixedPoints out` lies in the `ComparisonRegion`, has `p.z = 0` only at the three roots, has
   `p.z < 0` otherwise, and lies strictly below each apex-facet plane it is not a
   root of.

`corner_point_iff_label` (corner identity by point equality): two corners of
output facets are the same point iff they carry the same inherited label. The
predicate `FixedSupports out` bundles items 1–4 with it; `fixed_supports_of_box`
proves it for any relief in the `InReliefBox`.

Item 2 is the hypothesis form of the hull lemma (Theorem V, Lemma V5): every
facet's plane has every other fixed vertex strictly on its inner side and contains
exactly its own three (distinct) corners. `fixed_source_cross_supports` composes
items 3 and 4 with the transfer theorems: every fixed facet `out[i]`,
`i ≥ 1`, strictly supports every actual source vertex, and every actual source
facet supports every fixed vertex, with equality exactly at its own corners.

Proved with only the standard axioms. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.FixedSupportCompletion
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionC.SourcePlacementInputs
open ConvexUnfolding.SectionC.SourceReferenceGradients
open ConvexUnfolding.SectionC.SourceCurvatureCycle
open ConvexUnfolding.SectionD.SourceReferencePlanes
open ConvexUnfolding.SectionD.SourceFanReferenceSupport
open ConvexUnfolding.SectionE.SourceComparisonBounds
open ConvexUnfolding.SectionE.SourceComparisonPyramid
open ConvexUnfolding.SectionE.SourceComparisonTransfer
open ConvexUnfolding.RationalArea

/-- All corner points (reference parameter) of a list of fixed facets. -/
def fixedPoints (out : List EFacet) : List Q3 :=
  out.flatMap fun g => [(g.value 0).p0,(g.value 0).p1,(g.value 0).p2]

/-- `p` is one of the three corner points of `f`. -/
def IsCorner (f : EFacet) (p : Q3) : Prop :=
  p=(f.value 0).p0 ∨ p=(f.value 0).p1 ∨ p=(f.value 0).p2

theorem labels14_zero : labels14[0]?=some (0,1,2) := by decide +kernel

/-- A facet's support functional vanishes at its own corners. -/
theorem own_corners (f : EFacet) (hf : Oriented f) :
    signedSide (f.value 0) (f.value 0).p0=0 ∧ signedSide (f.value 0) (f.value 0).p1=0 ∧
      signedSide (f.value 0) (f.value 0).p2=0 := by
  have hv := value_corners f
  refine ⟨?_,?_,?_⟩
  · rw [signed_row_eq f hf,hv.1]; unfold rowValue; grind
  · rw [signed_row_eq f hf,hv.2.1]; unfold rowValue; grind
  · rw [signed_row_eq f hf,hv.2.2]; unfold rowValue; grind

theorem isCorner_zero (f : EFacet) (hf : Oriented f) (p : Q3) (h : IsCorner f p) :
    signedSide (f.value 0) p=0 := by
  have hc := own_corners f hf
  rcases h with rfl|rfl|rfl
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2

/-- Every fixed point is a labelled corner of some output facet, and is the point
of its label's table record at an admissible profile value. -/
theorem fixed_point_data (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out)
    (p : Q3) (hp : p∈fixedPoints out) :
    ∃ (k : Nat) (g : EFacet) (u : Labels) (j : Nat) (vj : VRec) (d : Rat), out[k]?=some g ∧ labels14[k]?=some u ∧ ECornerAt g u j p ∧
      vtab[j]?=some vj ∧ DOk glob vj d ∧ p=boxPoint vj T t0 t1 t2 eps d := by
  unfold fixedPoints at hp
  obtain ⟨g,hgm,hpg⟩ := List.mem_flatMap.mp hp
  obtain ⟨k,hg⟩ := List.mem_iff_getElem?.mp hgm
  obtain ⟨_,u,wa,wb,wc,ea,eb,ec,hu,hwa,hwb,hwc,hea,heb,hec,hge⟩ :=
    actual_facet_table env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh k g hg
  have hv := value_corners g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hpg
  rcases hpg with rfl|rfl|rfl
  · refine ⟨k,g,u,u.1,wa,ea,hg,hu,Or.inl ⟨rfl,rfl⟩,hwa,hea,?_⟩
    rw [hv.1,hge]; rfl
  · refine ⟨k,g,u,u.2.1,wb,eb,hg,hu,Or.inr (Or.inl ⟨rfl,rfl⟩),hwb,heb,?_⟩
    rw [hv.2.1,hge]; rfl
  · refine ⟨k,g,u,u.2.2,wc,ec,hg,hu,Or.inr (Or.inr ⟨rfl,rfl⟩),hwc,hec,?_⟩
    rw [hv.2.2,hge]; rfl

theorem corners_mem (out : List EFacet) (i : Nat) (f : EFacet) (hf : out[i]?=some f) :
    (f.value 0).p0∈fixedPoints out ∧ (f.value 0).p1∈fixedPoints out ∧
      (f.value 0).p2∈fixedPoints out := by
  have hm := List.mem_of_getElem? hf
  unfold fixedPoints
  refine ⟨?_,?_,?_⟩ <;> exact List.mem_flatMap.mpr ⟨f,hm,by simp⟩

/-- A coincidence of two corners makes the support row vanish identically. -/
theorem degenerate_row (F : RFacet Rat) (h : F.p0=F.p1 ∨ F.p1=F.p2 ∨ F.p0=F.p2) (x y z : Rat) :
    rowValue F x y z=0 := by
  rcases h with h|h|h <;> (unfold rowValue; rw [h]; grind)

/-- **Theorem A for the actual Lean fixed geometry (full conclusion, corners as points).** -/
theorem fixed_reference_supports (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out) :
    -- 1. size, parent facet and roots
    out.length=1798 ∧
    (∀ f : EFacet, out[0]?=some f →
      (f.value 0).p0=origin ∧ (f.value 0).p1=port ∧ (f.value 0).p2=thirdRoot) ∧
    origin∈fixedPoints out ∧ port∈fixedPoints out ∧ thirdRoot∈fixedPoints out ∧
    -- 2. interface 3 with equality exactly at incidence; distinct corners
    (∀ (i : Nat) (f : EFacet), out[i]?=some f →
      (∀ p, p∈fixedPoints out →
        signedSide (f.value 0) p≤0 ∧ (signedSide (f.value 0) p=0 ↔ IsCorner f p)) ∧
      (f.value 0).p0≠(f.value 0).p1 ∧ (f.value 0).p1≠(f.value 0).p2 ∧
      (f.value 0).p0≠(f.value 0).p2) ∧
    -- 3. interface 2: the comparison apex
    (∀ (i : Nat) (f : EFacet), out[i]?=some f → 1≤i → signedSide (f.value 0) apex<0) ∧
    -- 4. interface 1 and the parent plane
    (∀ p, p∈fixedPoints out →
      ComparisonRegion p ∧ (p.z=0 → p=origin ∨ p=port ∨ p=thirdRoot) ∧
      (p≠origin → p≠port → p≠thirdRoot → p.z<0) ∧
      (p≠origin → p≠thirdRoot → leftValue sideGradient p<0) ∧
      (p≠port → p≠thirdRoot → rightValue sideGradient p<0) ∧
      (p≠origin → p≠port → leftValue baseGradient p<0)) := by
  have hlen := actual_length env hrun _ out hh
  -- interface 1 at a fixed point
  have hI1 : ∀ p, p∈fixedPoints out →
      ComparisonRegion p ∧ (p.z=0 → p=origin ∨ p=port ∨ p=thirdRoot) ∧
      (p≠origin → p≠port → p≠thirdRoot → p.z<0) ∧
      (p≠origin → p≠thirdRoot → leftValue sideGradient p<0) ∧
      (p≠port → p≠thirdRoot → rightValue sideGradient p<0) ∧
      (p≠origin → p≠port → leftValue baseGradient p<0) := by
    intro p hp
    obtain ⟨_,_,_,j,vj,d,_,_,_,hj,hd,rfl⟩ :=
      fixed_point_data env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh p hp
    obtain ⟨e0,e1,e2,hz,hl,hr,hb,hreg⟩ := vertex_comparison T t0 t1 t2 eps hT h0lo h0hi h1lo h1hi
      h2lo h2hi heps0 heps1 j vj d hj hd
    refine ⟨hreg,?_,?_,?_,?_,?_⟩
    · intro hz0
      by_cases j0 : j=0
      · exact Or.inl (e0 j0)
      by_cases j1 : j=1
      · exact Or.inr (Or.inl (e1 j1))
      by_cases j2 : j=2
      · exact Or.inr (Or.inr (e2 j2))
      have := hz j0 j1 j2
      rw [hz0] at this
      exact absurd this (by decide)
    · intro n0 n1 n2
      exact hz (fun h => n0 (e0 h)) (fun h => n1 (e1 h)) (fun h => n2 (e2 h))
    · intro n0 n2
      exact hl (fun h => n0 (e0 h)) (fun h => n2 (e2 h))
    · intro n1 n2
      exact hr (fun h => n1 (e1 h)) (fun h => n2 (e2 h))
    · intro n0 n1
      exact hb (fun h => n0 (e0 h)) (fun h => n1 (e1 h))
  -- the parent facet
  have hpar : ∀ f : EFacet, out[0]?=some f →
      (f.value 0).p0=origin ∧ (f.value 0).p1=port ∧ (f.value 0).p2=thirdRoot := by
    intro f hf
    obtain ⟨_,t,va,vb,vc,da,db,dc,ht,ha,hb,hc,hda,hdb,hdc,hfe⟩ :=
      actual_facet_table env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh 0 f hf
    rw [labels14_zero] at ht
    cases Option.some.inj ht
    have hv := value_corners f
    have c0 := (vertex_comparison T t0 t1 t2 eps hT h0lo h0hi h1lo h1hi h2lo h2hi heps0 heps1
      0 va da ha hda).1 rfl
    have c1 := (vertex_comparison T t0 t1 t2 eps hT h0lo h0hi h1lo h1hi h2lo h2hi heps0 heps1
      1 vb db hb hdb).2.1 rfl
    have c2 := (vertex_comparison T t0 t1 t2 eps hT h0lo h0hi h1lo h1hi h2lo h2hi heps0 heps1
      2 vc dc hc hdc).2.2.1 rfl
    refine ⟨?_,?_,?_⟩
    · rw [hv.1,hfe,← c0]; rfl
    · rw [hv.2.1,hfe,← c1]; rfl
    · rw [hv.2.2,hfe,← c2]; rfl
  have hf0 : ∃ f, out[0]?=some f := by
    have h0 : 0<out.length := by rw [hlen]; decide
    exact ⟨out[0],List.getElem?_eq_getElem h0⟩
  obtain ⟨f0,hf0⟩ := hf0
  obtain ⟨e0,e1,e2⟩ := hpar f0 hf0
  have hroots := corners_mem out 0 f0 hf0
  rw [e0,e1,e2] at hroots
  -- the apex
  have hapex : ∀ (i : Nat) (f : EFacet), out[i]?=some f → 1≤i → signedSide (f.value 0) apex<0 :=
    fun i f hf hi => apex_strict env hrun T t0 t1 t2 eps xi hT h0lo h0hi h1lo h1hi h2lo h2hi
      heps0 heps1 hxi0 hxi1 out hh i hi f hf
  refine ⟨hlen,hpar,hroots.1,hroots.2.1,hroots.2.2,?_,hapex,hI1⟩
  intro i f hf
  obtain ⟨hof,t,_,_,_,_,_,_,ht,_⟩ :=
    actual_facet_table env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh i f hf
  have hsupp : ∀ p, p∈fixedPoints out →
      signedSide (f.value 0) p≤0 ∧ (signedSide (f.value 0) p=0 ↔ IsCorner f p) := by
    intro p hp
    obtain ⟨k,g,u,j,_,_,hg,hu,hpc,_,_,_⟩ :=
      fixed_point_data env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh p hp
    by_cases hin : j=t.1 ∨ j=t.2.1 ∨ j=t.2.2
    · -- the label is a corner label of f: the point is that corner
      have hcor : IsCorner f p := by
        rcases hin with h|h|h
        · exact Or.inl (corner_label_point env hrun _ out hh i k f g hf hg t u ht hu j _ p
            (Or.inl ⟨h.symm,rfl⟩) hpc).symm
        · exact Or.inr (Or.inl (corner_label_point env hrun _ out hh i k f g hf hg t u ht hu j _ p
            (Or.inr (Or.inl ⟨h.symm,rfl⟩)) hpc).symm)
        · exact Or.inr (Or.inr (corner_label_point env hrun _ out hh i k f g hf hg t u ht hu j _ p
            (Or.inr (Or.inr ⟨h.symm,rfl⟩)) hpc).symm)
      have hz := isCorner_zero f hof p hcor
      exact ⟨by rw [hz]; exact Rat.le_refl,⟨fun _ => hcor,fun _ => hz⟩⟩
    · -- otherwise strict, by the theorem
      have hs := fixed_facets_strict env hrun T t0 t1 t2 eps xi hT h0lo h0hi h1lo h1hi h2lo h2hi
        heps0 heps1 hxi0 hxi1 out hh i k f g hf hg t u ht hu
      have hne : j≠t.1 ∧ j≠t.2.1 ∧ j≠t.2.2 :=
        ⟨fun h => hin (Or.inl h),fun h => hin (Or.inr (Or.inl h)),fun h => hin (Or.inr (Or.inr h))⟩
      have hlt : signedSide (f.value 0) p<0 := by
        rcases hpc with ⟨hj,rfl⟩|⟨hj,rfl⟩|⟨hj,rfl⟩ <;> subst hj
        · exact hs.1 hne
        · exact hs.2.1 hne
        · exact hs.2.2 hne
      refine ⟨Rat.le_of_lt hlt,⟨fun h => absurd h (Rat.ne_of_lt hlt),fun h => ?_⟩⟩
      exact absurd (isCorner_zero f hof p h) (Rat.ne_of_lt hlt)
  refine ⟨hsupp,?_⟩
  -- distinct corners
  have hv := value_corners f
  have key : ∀ (h : (refFacet f).p0=(refFacet f).p1 ∨ (refFacet f).p1=(refFacet f).p2 ∨
      (refFacet f).p0=(refFacet f).p2), False := by
    intro h
    by_cases hi : i=0
    · subst hi
      rw [hf0] at hf; cases Option.some.inj hf
      have e : (f0.value 0).p0=(f0.value 0).p1 ∨ (f0.value 0).p1=(f0.value 0).p2 ∨
          (f0.value 0).p0=(f0.value 0).p2 := by
        rw [hv.1,hv.2.1,hv.2.2]
        rcases h with h|h|h <;> simp only [h,true_or,or_true]
      rw [e0,e1,e2] at e
      rcases e with e|e|e
      · have := congrArg Q3.x e; simp only [origin,port] at this; exact absurd this (by decide +kernel)
      · have := congrArg Q3.y e
        simp only [port,thirdRoot,samplePoint] at this
        have := rootY_positive; grind
      · have := congrArg Q3.x e; simp only [origin,thirdRoot,samplePoint] at this
        exact absurd this (by decide +kernel)
    · have ha := hapex i f hf (by omega)
      have hz : signedSide (f.value 0) apex=0 :=
        (signed_row_eq f hof apex).mpr (degenerate_row _ h _ _ _)
      rw [hz] at ha
      exact absurd ha (by decide)
  have tr : ∀ (P Q : RPt Rat), (⟨P.x,P.y,P.z⟩ : Q3)=⟨Q.x,Q.y,Q.z⟩ → P=Q := by
    intro P Q h
    cases P; cases Q
    simp only [Q3.mk.injEq] at h
    obtain ⟨h1,h2,h3⟩ := h
    rw [h1,h2,h3]
  refine ⟨fun h => key (Or.inl (tr _ _ (by rw [← hv.1,← hv.2.1]; exact h))),
    fun h => key (Or.inr (Or.inl (tr _ _ (by rw [← hv.2.1,← hv.2.2]; exact h)))),
    fun h => key (Or.inr (Or.inr (tr _ _ (by rw [← hv.1,← hv.2.2]; exact h))))⟩

/-- **Corner identity by point equality.** Two corners of actual fixed facets are
the same point iff they carry the same inherited label (for every box point). -/
theorem corner_point_iff_label (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out)
    (i k : Nat) (f g : EFacet) (hf : out[i]?=some f) (hg : out[k]?=some g)
    (t u : Labels) (ht : labels14[i]?=some t) (hu : labels14[k]?=some u)
    (j j' : Nat) (p q : Q3) (hp : ECornerAt f t j p) (hq : ECornerAt g u j' q) :
    p=q ↔ j=j' := by
  constructor
  · intro hpq
    by_cases hjj : j=j'
    · exact hjj
    exfalso
    obtain ⟨_,_,_,_,_,hsupp,_,_⟩ := fixed_reference_supports env hrun T t0 t1 t2 eps xi hT h0lo h0hi
      h1lo h1hi h2lo h2hi heps0 heps1 hxi0 hxi1 out hh
    obtain ⟨_,d01,d12,d02⟩ := hsupp i f hf
    by_cases hin : j'=t.1 ∨ j'=t.2.1 ∨ j'=t.2.2
    · -- `q` is the corner of `f` labelled `j'`, a different position from `p`'s
      have hq' : ECornerAt f t j' q := by
        rcases hin with h|h|h
        · exact Or.inl ⟨h.symm,corner_label_point env hrun _ out hh i k f g hf hg t u ht hu j' _ q
            (Or.inl ⟨h.symm,rfl⟩) hq⟩
        · exact Or.inr (Or.inl ⟨h.symm,corner_label_point env hrun _ out hh i k f g hf hg t u ht hu j' _ q
            (Or.inr (Or.inl ⟨h.symm,rfl⟩)) hq⟩)
        · exact Or.inr (Or.inr ⟨h.symm,corner_label_point env hrun _ out hh i k f g hf hg t u ht hu j' _ q
            (Or.inr (Or.inr ⟨h.symm,rfl⟩)) hq⟩)
      rcases hp with ⟨a1,rfl⟩|⟨a1,rfl⟩|⟨a1,rfl⟩ <;> rcases hq' with ⟨b1,b2⟩|⟨b1,b2⟩|⟨b1,b2⟩ <;>
        first
        | exact hjj (a1.symm.trans b1)
        | exact d01 (hpq.trans b2.symm)
        | exact d12 (hpq.trans b2.symm)
        | exact d02 (hpq.trans b2.symm)
        | exact d01 (b2.trans hpq.symm)
        | exact d12 (b2.trans hpq.symm)
        | exact d02 (b2.trans hpq.symm)
    · -- otherwise `q` is strictly inside `f`, but `p` is a corner of `f`
      obtain ⟨hof,_⟩ := actual_facet_table env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh i f hf
      have hs := fixed_facets_strict env hrun T t0 t1 t2 eps xi hT h0lo h0hi h1lo h1hi h2lo h2hi
        heps0 heps1 hxi0 hxi1 out hh i k f g hf hg t u ht hu
      have hne : j'≠t.1 ∧ j'≠t.2.1 ∧ j'≠t.2.2 :=
        ⟨fun h => hin (Or.inl h),fun h => hin (Or.inr (Or.inl h)),fun h => hin (Or.inr (Or.inr h))⟩
      have hlt : signedSide (f.value 0) q<0 := by
        rcases hq with ⟨hj,rfl⟩|⟨hj,rfl⟩|⟨hj,rfl⟩ <;> subst hj
        · exact hs.1 hne
        · exact hs.2.1 hne
        · exact hs.2.2 hne
      have hpc : IsCorner f p := by
        rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hz := isCorner_zero f hof p hpc
      rw [hpq] at hz
      rw [hz] at hlt
      exact absurd hlt (by decide)
  · intro hjj
    subst hjj
    exact corner_label_point env hrun _ out hh i k f g hf hg t u ht hu j p q hp hq

/-- The full Theorem A conclusion for a fixed output `out`, as a named predicate
(the conclusion of `fixed_reference_supports` together with
`corner_point_iff_label`), for use as a hypothesis by the hull-validity argument. -/
def FixedSupports (out : List EFacet) : Prop :=
    out.length=1798 ∧
    (∀ f : EFacet, out[0]?=some f →
      (f.value 0).p0=origin ∧ (f.value 0).p1=port ∧ (f.value 0).p2=thirdRoot) ∧
    origin∈fixedPoints out ∧ port∈fixedPoints out ∧ thirdRoot∈fixedPoints out ∧
    (∀ (i : Nat) (f : EFacet), out[i]?=some f →
      (∀ p, p∈fixedPoints out →
        signedSide (f.value 0) p≤0 ∧ (signedSide (f.value 0) p=0 ↔ IsCorner f p)) ∧
      (f.value 0).p0≠(f.value 0).p1 ∧ (f.value 0).p1≠(f.value 0).p2 ∧
      (f.value 0).p0≠(f.value 0).p2) ∧
    (∀ (i : Nat) (f : EFacet), out[i]?=some f → 1≤i → signedSide (f.value 0) apex<0) ∧
    (∀ p, p∈fixedPoints out →
      ComparisonRegion p ∧ (p.z=0 → p=origin ∨ p=port ∨ p=thirdRoot) ∧
      (p≠origin → p≠port → p≠thirdRoot → p.z<0) ∧
      (p≠origin → p≠thirdRoot → leftValue sideGradient p<0) ∧
      (p≠port → p≠thirdRoot → rightValue sideGradient p<0) ∧
      (p≠origin → p≠port → leftValue baseGradient p<0)) ∧
    (∀ (i k : Nat) (f g : EFacet) (t u : Labels), out[i]?=some f → out[k]?=some g →
      labels14[i]?=some t → labels14[k]?=some u →
      ∀ (j j' : Nat) (p q : Q3), ECornerAt f t j p → ECornerAt g u j' q → (p=q ↔ j=j'))

/-- `fixed_reference_supports` for any relief in the `InReliefBox`
(the form in which box membership of the selected relief is to be supplied). -/
theorem fixed_supports_of_box (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (relief : Nat → Rat) (T t0 t1 t2 eps xi : Rat)
    (hbox : InReliefBox ((glob.f0n:Rat)/glob.f0d) ((glob.f1n:Rat)/glob.f1d) ((glob.f2n:Rat)/glob.f2d)
      relief T t0 t1 t2 eps xi)
    (out : List EFacet) (hh : history (MacroCircuitLift.facets env) (fixedActions relief)=some out) :
    FixedSupports out := by
  obtain ⟨hT,h0lo,h0hi,h1lo,h1hi,h2lo,h2hi,heps0,heps1,hxi0,hxi1,hrel⟩ := hbox
  subst hrel
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := fixed_reference_supports env hrun T t0 t1 t2 eps xi hT h0lo h0hi
    h1lo h1hi h2lo h2hi heps0 heps1 hxi0 hxi1 out hh
  exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,fun i k f g t u hf hg ht hu =>
    corner_point_iff_label env hrun T t0 t1 t2 eps xi hT h0lo h0hi h1lo h1hi h2lo h2hi heps0 heps1
      hxi0 hxi1 out hh i k f g hf hg t u ht hu⟩

/-- The hypotheses of the `actual_fixed_supports_sources`, for every
non-parent fixed facet. -/
theorem fixed_supports_roots_apex (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out)
    (i : Nat) (hi : 1≤i) (f : EFacet) (hf : out[i]?=some f) :
    signedSide (f.value 0) origin≤0 ∧ signedSide (f.value 0) port≤0 ∧
      signedSide (f.value 0) thirdRoot≤0 ∧ signedSide (f.value 0) apex<0 := by
  obtain ⟨_,_,h0,h1,h2,hs,ha,_⟩ := fixed_reference_supports env hrun T t0 t1 t2 eps xi hT h0lo h0hi
    h1lo h1hi h2lo h2hi heps0 heps1 hxi0 hxi1 out hh
  exact ⟨((hs i f hf).1 _ h0).1,((hs i f hf).1 _ h1).1,((hs i f hf).1 _ h2).1,ha i f hf hi⟩

/-- **The two cross interfaces with the actual source patch** (transfer
composed with Theorem A): every non-parent fixed facet strictly supports every
actual source vertex, and every actual source facet supports every fixed vertex
with equality exactly at its own corners. The source parameters `Ts L weights`
are independent of the box parameters here. -/
theorem fixed_source_cross_supports (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out)
    (Ts L : Nat) (weights : List Nat) (hN : 0<weights.length) (hTs : 0<Ts)
    (hw : ∀ w, w∈weights → 0<w) (hs : weights.sum=3*Ts) :
    (∀ (i : Nat) (f : EFacet), out[i]?=some f → 1≤i →
      ∀ q, q∈SourceConstructor.sourceHeights Ts L weights
          (SourceFinitePrecision.initialBits Ts weights.length L) →
        signedSide (f.value 0) (samplePoint q)<0) ∧
    (∀ p, p∈fixedPoints out →
      ∀ sf, sf∈SourceRootedFan.macroSourceFan env Ts L weights
          (SourceFinitePrecision.initialBits Ts weights.length L) →
        signedSide (sf.value 0) p≤0 ∧
        (signedSide (sf.value 0) p=0 ↔
          p=(sf.value 0).p0 ∨ p=(sf.value 0).p1 ∨ p=(sf.value 0).p2)) := by
  obtain ⟨_,_,_,_,_,_,_,hI1⟩ := fixed_reference_supports env hrun T t0 t1 t2 eps xi hT h0lo h0hi
    h1lo h1hi h2lo h2hi heps0 heps1 hxi0 hxi1 out hh
  refine ⟨?_,?_⟩
  · intro i f hf hi q hq
    obtain ⟨a,b,c,d⟩ := fixed_supports_roots_apex env hrun T t0 t1 t2 eps xi hT h0lo h0hi h1lo h1hi
      h2lo h2hi heps0 heps1 hxi0 hxi1 out hh i hi f hf
    exact actual_fixed_supports_sources Ts L weights hN hTs hw hs (f.value 0) a b c d q hq
  · intro p hp sf hsf
    obtain ⟨hreg,hz,_⟩ := hI1 p hp
    exact actual_source_equality_from_comparison env hrun Ts L weights hN hTs hw hs p hreg hz sf hsf

end ConvexUnfolding.SectionI.FixedSupportCompletion

module

public import ConvexUnfolding.Nets.FixedSupport.FixedSupportAssembly
public import ConvexUnfolding.Nets.FixedSupport.IntraFast2

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Interface 1: every fixed vertex in the comparison region

For every point of the Theorem A box and every table vertex `j` (inherited
labels `0 … 900`) with any admissible profile value, the point it denotes
(`boxPoint`) satisfies:

* labels `0, 1, 2` are exactly the roots `origin`, `port`, `thirdRoot`;
* every other vertex has strictly negative height (the source-parent plane);
* every vertex not on an apex facet lies strictly below that facet's plane:
  `leftValue sideGradient` (apex facet `(2,0,A)`), `rightValue sideGradient`
  (`(1,2,A)`), `leftValue baseGradient` (`(0,1,A)`);
* hence `ComparisonRegion` (weak inequalities, equality only at the incident roots).

Proof: four kernel row checks (`left_rows`, `right_rows`, `base_rows`,
`parent_rows`; 3·899 + 898 rows with the checker `rowCheck`, whose
soundness is `RowCertificate.rowCheck_sound`), plus exact plane identities
(`left_identity` …) turning the support row of each apex facet into the plane functional. The apex record is the `apexRec` (checked against
the `apex` by `apex_ok`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.FixedSupportCompletion
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionD.SourceReferencePlanes
open ConvexUnfolding.SectionC.SourceReferenceGradients
open ConvexUnfolding.SectionC.SourcePlacementInputs
open ConvexUnfolding.SectionC.SourceCurvatureCycle
open ConvexUnfolding.SectionE.SourceComparisonBounds
open ConvexUnfolding.SectionE.SourceComparisonPyramid
open ConvexUnfolding.SectionE.SourceComparisonTransfer
open ConvexUnfolding.RationalArea

set_option maxRecDepth 100000

/-! ### The three root records -/

def root0 : VRec := ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,0⟩
def root1 : VRec := ⟨⟨glob.dx,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,0⟩
def root2 : VRec :=
  ⟨⟨230344386280611654799899571593522271520712204222159989062060458335611547059934813382311955024829159462903614100139472710305063985058755406251137347435742868004667392,0⟩,
   ⟨230344386280611654799899571593522271867295915987261846509362231353497010510970657745917465005861203272532086805018584368781544910928157703146651457025386129576165376,0⟩,
   ⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,0⟩

theorem vtab_root0 : vtab[0]?=some root0 := by decide +kernel
theorem vtab_root1 : vtab[1]?=some root1 := by decide +kernel
theorem vtab_root2 : vtab[2]?=some root2 := by decide +kernel

theorem root2_x : (root2.x.val:Rat)=(1/2:Rat)*glob.dx := by decide +kernel
theorem root2_y : (root2.y.val:Rat)=rootY*glob.dx := by decide +kernel

/-- `facetRows` with the leaner row evaluation `rowN`. -/
def facetRowsN (G : CGlob) (fp : FPre) (ia ib ic : Nat) : Nat → List VRec → Bool
  | _,[] => true
  | j,v::vs => ((Nat.beq j ia || Nat.beq j ib || Nat.beq j ic) || rowN G fp v) &&
      facetRowsN G fp ia ib ic (j+1) vs

theorem facetRowsN_eq (G : CGlob) (fp : FPre) (ia ib ic : Nat) :
    ∀ (j : Nat) (vs : List VRec), facetRowsN G fp ia ib ic j vs = facetRows G fp ia ib ic j vs
  | _,[] => rfl
  | j,v::vs => by
    simp only [facetRowsN, facetRows, rowN_eq, facetRowsN_eq G fp ia ib ic (j+1) vs]

/-! ### Kernel row checks: the three apex facets and the parent facet -/

/-- Apex facet `(2,0,A)` in the cyclic order `(0,A,2)`: plane `leftValue sideGradient`. -/
theorem left_rows : facetRows glob (mkPre root0 apexRec root2) 0 2 2 0 vtab=true := by
  rw [← facetRowsN_eq]; decide +kernel

/-- Apex facet `(1,2,A)`: plane `rightValue sideGradient`. -/
theorem right_rows : facetRows glob (mkPre root1 root2 apexRec) 1 2 2 0 vtab=true := by
  rw [← facetRowsN_eq]; decide +kernel

/-- Apex facet `(0,1,A)`: plane `leftValue baseGradient`. -/
theorem base_rows : facetRows glob (mkPre root0 root1 apexRec) 0 1 1 0 vtab=true := by
  rw [← facetRowsN_eq]; decide +kernel

/-- The source-parent facet `(0,1,2)`: plane `z = 0`. -/
theorem parent_rows : facetRows glob (mkPre root0 root1 root2) 0 1 2 0 vtab=true := by
  rw [← facetRowsN_eq]; decide +kernel

/-! ### Points of the records -/

/-- The point denoted by a table vertex at a box point, as a `Q3`. -/
def boxPoint (v : VRec) (T t0 t1 t2 eps d : Rat) : Q3 :=
  ⟨(v.pt glob (1/T) t0 t1 t2 eps d).x,(v.pt glob (1/T) t0 t1 t2 eps d).y,
    (v.pt glob (1/T) t0 t1 t2 eps d).z⟩

theorem dx_ne : (glob.dx:Rat)≠0 := Rat.ne_of_gt (by exact_mod_cast glob_dx)

theorem dok_zero (v : VRec) (hv : v.dm=0) : DOk glob v 0 := by
  refine ⟨Rat.le_refl,?_⟩
  rw [hv]; simp

theorem dok_dm_zero (v : VRec) (hv : v.dm=0) (d : Rat) (h : DOk glob v d) : d=0 := by
  obtain ⟨h0,h1⟩ := h
  rw [hv] at h1
  have hD : (0:Rat)<(glob.dD:Rat) := by exact_mod_cast glob_dD
  have : d*(glob.dD:Rat)≤0 := by simpa using h1
  by_cases hd : d=0
  · exact hd
  · have hp : 0<d := by grind
    have := Rat.mul_pos hp hD
    grind

theorem root0_pt (t3 t0 t1 t2 eps : Rat) : root0.pt glob t3 t0 t1 t2 eps 0=⟨0,0,0⟩ := by
  simp only [VRec.pt,root0,SP.val]
  push_cast
  congr 1 <;> grind

theorem root1_pt (t3 t0 t1 t2 eps : Rat) : root1.pt glob t3 t0 t1 t2 eps 0=⟨1,0,0⟩ := by
  have hdx := dx_ne
  simp only [VRec.pt,root1,SP.val]
  push_cast
  congr 1 <;> grind

theorem root2_pt (t3 t0 t1 t2 eps : Rat) : root2.pt glob t3 t0 t1 t2 eps 0=⟨1/2,rootY,0⟩ := by
  have hdx := dx_ne
  have hx := root2_x
  have hy := root2_y
  unfold VRec.pt
  rw [hx,hy]
  simp only [root2,SP.val]
  push_cast
  congr 1 <;> grind

theorem apex_pt (t3 t0 t1 t2 eps : Rat) :
    apexRec.pt glob t3 t0 t1 t2 eps 0=⟨1/2,centerY,comparisonHeight⟩ := by
  rw [apexMatches_sound glob glob_dx glob_dh apexRec apex_ok t3 t0 t1 t2 eps]
  rfl

theorem apexRec_dm : apexRec.dm=0 := by decide +kernel

/-! ### Plane identities -/

theorem gap_pos : 0<rootY-centerY := by have h := fixed_center_bounds; grind

theorem half_gap_pos : 0<(rootY-centerY)/2 := by have h := gap_pos; grind

theorem left_identity (p : Q3) :
    rowValue ⟨⟨0,0,0⟩,⟨1/2,centerY,comparisonHeight⟩,⟨1/2,rootY,0⟩⟩ p.x p.y p.z=
      -((rootY-centerY)/2)*leftValue sideGradient p := by
  have hd : rootY-centerY≠0 := Rat.ne_of_gt gap_pos
  unfold rowValue leftValue sideGradient
  grind

theorem right_identity (p : Q3) :
    rowValue ⟨⟨1,0,0⟩,⟨1/2,rootY,0⟩,⟨1/2,centerY,comparisonHeight⟩⟩ p.x p.y p.z=
      -((rootY-centerY)/2)*rightValue sideGradient p := by
  have hd : rootY-centerY≠0 := Rat.ne_of_gt gap_pos
  unfold rowValue rightValue sideGradient
  grind

theorem base_identity (p : Q3) :
    rowValue ⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨1/2,centerY,comparisonHeight⟩⟩ p.x p.y p.z=
      -centerY*leftValue baseGradient p := by
  have hc : centerY≠0 := Rat.ne_of_gt fixed_center_bounds.1
  unfold rowValue leftValue baseGradient
  grind

theorem parent_identity (p : Q3) :
    rowValue ⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨1/2,rootY,0⟩⟩ p.x p.y p.z=-rootY*p.z := by
  unfold rowValue
  grind

theorem neg_of_row (c L : Rat) (hc : 0<c) (h : 0 < -c*L) : L<0 := by
  by_cases hL : L<0
  · exact hL
  · have := Rat.mul_nonneg (Rat.le_of_lt hc) (show 0≤L by grind)
    grind

theorem origin_parts : origin.z≤0 ∧ leftValue sideGradient origin≤0 ∧
    leftValue baseGradient origin≤0 := by
  unfold origin leftValue
  refine ⟨?_,?_,?_⟩ <;> grind

theorem port_parts : port.z≤0 ∧ rightValue sideGradient port≤0 ∧
    leftValue baseGradient port≤0 := by
  unfold port rightValue leftValue baseGradient
  refine ⟨?_,?_,?_⟩ <;> grind

theorem third_parts : thirdRoot.z≤0 ∧ leftValue sideGradient thirdRoot≤0 ∧
    rightValue sideGradient thirdRoot≤0 := by
  have hd : rootY-centerY≠0 := Rat.ne_of_gt gap_pos
  unfold thirdRoot samplePoint leftValue rightValue sideGradient
  refine ⟨?_,?_,?_⟩ <;> grind

/-! ### Interface 1 at the table level -/

/-- One kernel-checked row family gives strict positivity of the support row of a
root/apex facet at every non-incident table vertex. -/
theorem rows_pos (a b c : VRec) (ia ib ic : Nat) (hrows : facetRows glob (mkPre a b c) ia ib ic 0 vtab=true)
    (ha : a.dm=0) (hb : b.dm=0) (hc : c.dm=0)
    (T t0 t1 t2 eps : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260)
    (j : Nat) (vj : VRec) (d : Rat) (hj : vtab[j]?=some vj) (hd : DOk glob vj d)
    (h1 : j≠ia) (h2 : j≠ib) (h3 : j≠ic) :
    0<rowValue ⟨a.pt glob (1/T) t0 t1 t2 eps 0,b.pt glob (1/T) t0 t1 t2 eps 0,
      c.pt glob (1/T) t0 t1 t2 eps 0⟩ (boxPoint vj T t0 t1 t2 eps d).x
      (boxPoint vj T t0 t1 t2 eps d).y (boxPoint vj T t0 t1 t2 eps d).z := by
  have hok := facetRows_sound glob _ ia ib ic vtab 0 hrows j vj hj (by omega) (by omega) (by omega)
  exact rowPos_of_check a b c vj hok T t0 t1 t2 eps hT h0lo h0hi h1lo h1hi h2lo h2hi heps0 heps1
    0 0 0 d (dok_zero a ha) (dok_zero b hb) (dok_zero c hc) hd

/-- **Interface 1 (table level).** -/
theorem vertex_comparison (T t0 t1 t2 eps : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260)
    (j : Nat) (vj : VRec) (d : Rat) (hj : vtab[j]?=some vj) (hd : DOk glob vj d) :
    (j=0 → boxPoint vj T t0 t1 t2 eps d=origin) ∧
    (j=1 → boxPoint vj T t0 t1 t2 eps d=port) ∧
    (j=2 → boxPoint vj T t0 t1 t2 eps d=thirdRoot) ∧
    (j≠0 → j≠1 → j≠2 → (boxPoint vj T t0 t1 t2 eps d).z<0) ∧
    (j≠0 → j≠2 → leftValue sideGradient (boxPoint vj T t0 t1 t2 eps d)<0) ∧
    (j≠1 → j≠2 → rightValue sideGradient (boxPoint vj T t0 t1 t2 eps d)<0) ∧
    (j≠0 → j≠1 → leftValue baseGradient (boxPoint vj T t0 t1 t2 eps d)<0) ∧
    ComparisonRegion (boxPoint vj T t0 t1 t2 eps d) := by
  have r0 : root0.dm=0 := rfl
  have r1 : root1.dm=0 := rfl
  have r2 : root2.dm=0 := rfl
  have hA := apexRec_dm
  have hpos := fun (a b c : VRec) (ia ib ic : Nat) (hr : facetRows glob (mkPre a b c) ia ib ic 0 vtab=true)
      (ha : a.dm=0) (hb : b.dm=0) (hc : c.dm=0) (h1 : j≠ia) (h2 : j≠ib) (h3 : j≠ic) =>
    rows_pos a b c ia ib ic hr ha hb hc T t0 t1 t2 eps hT h0lo h0hi h1lo h1hi h2lo h2hi heps0 heps1
      j vj d hj hd h1 h2 h3
  -- the four strict families
  have hL : j≠0 → j≠2 → leftValue sideGradient (boxPoint vj T t0 t1 t2 eps d)<0 := by
    intro h1 h2
    have h := hpos _ _ _ 0 2 2 left_rows r0 hA r2 h1 h2 h2
    rw [root0_pt,apex_pt,root2_pt,left_identity] at h
    exact neg_of_row _ _ half_gap_pos h
  have hR : j≠1 → j≠2 → rightValue sideGradient (boxPoint vj T t0 t1 t2 eps d)<0 := by
    intro h1 h2
    have h := hpos _ _ _ 1 2 2 right_rows r1 r2 hA h1 h2 h2
    rw [root1_pt,root2_pt,apex_pt,right_identity] at h
    exact neg_of_row _ _ half_gap_pos h
  have hB : j≠0 → j≠1 → leftValue baseGradient (boxPoint vj T t0 t1 t2 eps d)<0 := by
    intro h1 h2
    have h := hpos _ _ _ 0 1 1 base_rows r0 r1 hA h1 h2 h2
    rw [root0_pt,root1_pt,apex_pt,base_identity] at h
    exact neg_of_row _ _ fixed_center_bounds.1 h
  have hZ : j≠0 → j≠1 → j≠2 → (boxPoint vj T t0 t1 t2 eps d).z<0 := by
    intro h1 h2 h3
    have h := hpos _ _ _ 0 1 2 parent_rows r0 r1 r2 h1 h2 h3
    rw [root0_pt,root1_pt,root2_pt,parent_identity] at h
    exact neg_of_row _ _ rootY_positive h
  -- the three roots
  have hE0 : j=0 → boxPoint vj T t0 t1 t2 eps d=origin := by
    intro h; subst h
    rw [vtab_root0] at hj; cases Option.some.inj hj
    rw [dok_dm_zero root0 r0 d hd]
    unfold boxPoint; rw [root0_pt]; rfl
  have hE1 : j=1 → boxPoint vj T t0 t1 t2 eps d=port := by
    intro h; subst h
    rw [vtab_root1] at hj; cases Option.some.inj hj
    rw [dok_dm_zero root1 r1 d hd]
    unfold boxPoint; rw [root1_pt]; rfl
  have hE2 : j=2 → boxPoint vj T t0 t1 t2 eps d=thirdRoot := by
    intro h; subst h
    rw [vtab_root2] at hj; cases Option.some.inj hj
    rw [dok_dm_zero root2 r2 d hd]
    unfold boxPoint; rw [root2_pt]; rfl
  refine ⟨hE0,hE1,hE2,hZ,hL,hR,hB,?_⟩
  -- weak region
  by_cases j0 : j=0
  · have hr := hR (by omega) (by omega)
    rw [hE0 j0] at hr ⊢
    obtain ⟨a,b,c⟩ := origin_parts
    exact ⟨a,b,Rat.le_of_lt hr,c⟩
  by_cases j1 : j=1
  · have hl := hL (by omega) (by omega)
    rw [hE1 j1] at hl ⊢
    obtain ⟨a,b,c⟩ := port_parts
    exact ⟨a,Rat.le_of_lt hl,b,c⟩
  by_cases j2 : j=2
  · have hb := hB (by omega) (by omega)
    rw [hE2 j2] at hb ⊢
    obtain ⟨a,b,c⟩ := third_parts
    exact ⟨a,b,c,Rat.le_of_lt hb⟩
  exact ⟨Rat.le_of_lt (hZ j0 j1 j2),Rat.le_of_lt (hL j0 j2),Rat.le_of_lt (hR j1 j2),
    Rat.le_of_lt (hB j0 j1)⟩

end ConvexUnfolding.SectionI.FixedSupportCompletion

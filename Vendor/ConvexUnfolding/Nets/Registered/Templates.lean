module

public import ConvexUnfolding.Nets.Registered.SSA
public import ConvexUnfolding.Polyhedron.LiteralStellarBirth

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Birth templates for the SSA compilation of the fixed history

Module `ConvexUnfolding.Nets.Registered.Templates`.

`VExpr` versions of the literal stellar-birth formulas: `edgeQ`, `edgeK`,
`scalar` (slope and normal), `area`, `side0/1/2`, `apex`, `birthPoint`. They have the same
operation order and the same numerals and notation (`a - b = a + -b`, `a / b = a * inv b`,
`n = const n`). Each comes with a **substitution lemma**: substituting the twelve parent
coordinates of a facet `f` for the slots gives exactly the inherited `Expr`. So
`VExpr.compile` (`ConvexUnfolding.Nets.Registered.SSA.compile_correct`) emits registers holding exactly the expressions
of `KeyedInterpreter.step`.

All substitution lemmas are definitional (`rfl` on formulas with symbolic arguments). The
twelve slots are `facetSlots f i`: `p0.x p0.y p0.z p1.x … normal.z` for `i = 0..11`
(default `p0.x` for larger `i`, so that every slot of a shadow store is meaningful).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)

instance : OfNat VExpr n := ⟨VExpr.const n⟩
instance : Add VExpr := ⟨VExpr.add⟩
instance : Mul VExpr := ⟨VExpr.mul⟩
instance : Neg VExpr := ⟨VExpr.neg⟩
instance : Sub VExpr := ⟨fun a b => a + -b⟩
instance : Div VExpr := ⟨fun a b => a * VExpr.inv b⟩

/-- Template points. -/
structure V3 where
  x : VExpr
  y : VExpr
  z : VExpr

def V3.subst (σ : Nat → Expr) (p : V3) : E3 := ⟨p.x.subst σ,p.y.subst σ,p.z.subst σ⟩
def V3.sub (p q : V3) : V3 := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩

theorem V3.sub_subst (σ : Nat → Expr) (p q : V3) : (p.sub q).subst σ=(p.subst σ).sub (q.subst σ) := rfl

/-! ## Scalar side formulas -/

def edgeQV (e : V3) : VExpr := e.x*e.x+e.y*e.y+VExpr.param*e.z*e.z
def edgeKV (e n : V3) : VExpr := e.y*n.x-e.x*n.y

theorem edgeQV_subst (σ : Nat → Expr) (e : V3) :
    (edgeQV e).subst σ=SectionC.LiteralStellarScalar.edgeQ (e.subst σ) := rfl
theorem edgeKV_subst (σ : Nat → Expr) (e n : V3) :
    (edgeKV e n).subst σ=SectionC.LiteralStellarScalar.edgeK (e.subst σ) (n.subst σ) := rfl

/-- The slope and normal of `LiteralStellarScalar.scalar`, as templates. -/
structure VSide where
  slope : VExpr
  normal : V3

def scalarV (beta R : Rat) (A : VExpr) (n e : V3) : VSide :=
  let u := VExpr.param
  let r := VExpr.const R
  let b := VExpr.const beta
  let q := edgeQV e
  let K := edgeKV e n
  let D := b*A+r*u*K
  let X := u*r*r*q*n.z*n.z/(D*D)
  let T := n.z/(2*D)*(1-X/4)
  let mx := e.y*n.z-u*e.z*n.y
  let my := u*e.z*n.x-e.x*n.z
  let mz := e.x*n.y-e.y*n.x
  let z := q*u*r*r*T*T
  let Z := (1-z)*n.z+2*u*r*T*mz
  let nx := ((1-z)*n.x+2*r*T*mx)/(1+z)
  let ny := ((1-z)*n.y+2*r*T*my)/(1+z)
  let nz := Z/(1+z)
  ⟨2*T*A/Z,⟨nx,ny,nz⟩⟩

theorem scalarV_slope (σ : Nat → Expr) (beta R : Rat) (A : VExpr) (n e : V3) :
    (scalarV beta R A n e).slope.subst σ=
      (SectionC.LiteralStellarScalar.scalar beta R (A.subst σ) (n.subst σ) (e.subst σ)).slope := rfl

theorem scalarV_normal (σ : Nat → Expr) (beta R : Rat) (A : VExpr) (n e : V3) :
    (scalarV beta R A n e).normal.subst σ=
      (SectionC.LiteralStellarScalar.scalar beta R (A.subst σ) (n.subst σ) (e.subst σ)).normal := rfl

/-! ## Facet slots and birth formulas -/

/-- The twelve slots of a parent facet: `p0, p1, p2, normal`, each `x y z`. -/
def slotP0 : V3 := ⟨.var 0,.var 1,.var 2⟩
def slotP1 : V3 := ⟨.var 3,.var 4,.var 5⟩
def slotP2 : V3 := ⟨.var 6,.var 7,.var 8⟩
def slotN : V3 := ⟨.var 9,.var 10,.var 11⟩

/-- The slot values of a facet. -/
def facetSlots (f : EFacet) (i : Nat) : Expr :=
  [f.p0.x,f.p0.y,f.p0.z,f.p1.x,f.p1.y,f.p1.z,f.p2.x,f.p2.y,f.p2.z,f.normal.x,f.normal.y,f.normal.z].getD i
    f.p0.x

theorem slotP0_subst (f : EFacet) : slotP0.subst (facetSlots f)=f.p0 := rfl
theorem slotP1_subst (f : EFacet) : slotP1.subst (facetSlots f)=f.p1 := rfl
theorem slotP2_subst (f : EFacet) : slotP2.subst (facetSlots f)=f.p2 := rfl
theorem slotN_subst (f : EFacet) : slotN.subst (facetSlots f)=f.normal := rfl

def areaV : VExpr :=
  let e := slotP1.sub slotP0
  let g := slotP2.sub slotP0
  (e.x*g.y-e.y*g.x)/slotN.z

theorem areaV_subst (f : EFacet) : areaV.subst (facetSlots f)=SectionC.LiteralStellarBirth.area f := rfl

def side0V (b : Birth) : VSide := scalarV b.b0 b.relief areaV slotN (slotP2.sub slotP1)
def side1V (b : Birth) : VSide := scalarV b.b1 b.relief areaV slotN (slotP0.sub slotP2)
def side2V (b : Birth) : VSide := scalarV b.b2 b.relief areaV slotN (slotP1.sub slotP0)

theorem side0V_slope (f : EFacet) (b : Birth) :
    (side0V b).slope.subst (facetSlots f)=(SectionC.LiteralStellarBirth.side0 f b).slope := by
  rw [side0V,scalarV_slope,areaV_subst,slotN_subst,V3.sub_subst,slotP2_subst,slotP1_subst]; rfl
theorem side1V_slope (f : EFacet) (b : Birth) :
    (side1V b).slope.subst (facetSlots f)=(SectionC.LiteralStellarBirth.side1 f b).slope := by
  rw [side1V,scalarV_slope,areaV_subst,slotN_subst,V3.sub_subst,slotP0_subst,slotP2_subst]; rfl
theorem side2V_slope (f : EFacet) (b : Birth) :
    (side2V b).slope.subst (facetSlots f)=(SectionC.LiteralStellarBirth.side2 f b).slope := by
  rw [side2V,scalarV_slope,areaV_subst,slotN_subst,V3.sub_subst,slotP1_subst,slotP0_subst]; rfl
theorem side0V_normal (f : EFacet) (b : Birth) :
    (side0V b).normal.subst (facetSlots f)=(SectionC.LiteralStellarBirth.side0 f b).normal := by
  rw [side0V,scalarV_normal,areaV_subst,slotN_subst,V3.sub_subst,slotP2_subst,slotP1_subst]; rfl
theorem side1V_normal (f : EFacet) (b : Birth) :
    (side1V b).normal.subst (facetSlots f)=(SectionC.LiteralStellarBirth.side1 f b).normal := by
  rw [side1V,scalarV_normal,areaV_subst,slotN_subst,V3.sub_subst,slotP0_subst,slotP2_subst]; rfl
theorem side2V_normal (f : EFacet) (b : Birth) :
    (side2V b).normal.subst (facetSlots f)=(SectionC.LiteralStellarBirth.side2 f b).normal := by
  rw [side2V,scalarV_normal,areaV_subst,slotN_subst,V3.sub_subst,slotP1_subst,slotP0_subst]; rfl

def inverseSlopeV (s : VExpr) : VExpr := 1/s
def inverseSumV (s0 s1 s2 : VExpr) : VExpr := ((0+inverseSlopeV s0)+inverseSlopeV s1)+inverseSlopeV s2
def weightV (s S : VExpr) : VExpr := inverseSlopeV s/S
def coordinateV (l0 l1 l2 p0 p1 p2 : VExpr) : VExpr := ((0+l0*p0)+l1*p1)+l2*p2

def apexV (p0 p1 p2 : V3) (s0 s1 s2 : VExpr) (R : Rat) : V3 :=
  let S := inverseSumV s0 s1 s2
  let l0 := weightV s0 S
  let l1 := weightV s1 S
  let l2 := weightV s2 S
  ⟨coordinateV l0 l1 l2 p0.x p1.x p2.x+0,
   coordinateV l0 l1 l2 p0.y p1.y p2.y+0,
   coordinateV l0 l1 l2 p0.z p1.z p2.z+VExpr.const R/S⟩

theorem apexV_subst (σ : Nat → Expr) (p0 p1 p2 : V3) (s0 s1 s2 : VExpr) (R : Rat) :
    (apexV p0 p1 p2 s0 s1 s2 R).subst σ=
      SectionC.LiteralStellarBirth.apex (p0.subst σ) (p1.subst σ) (p2.subst σ)
        (s0.subst σ) (s1.subst σ) (s2.subst σ) R := rfl

/-- The template of `birthPoint`. -/
def birthPointV (b : Birth) : V3 :=
  apexV slotP0 slotP1 slotP2 (side0V b).slope (side1V b).slope (side2V b).slope b.relief

/-- **The birth template is the inherited birth point.** -/
theorem birthPointV_subst (f : EFacet) (b : Birth) :
    (birthPointV b).subst (facetSlots f)=SectionC.LiteralStellarBirth.birthPoint f b := by
  rw [birthPointV,apexV_subst,slotP0_subst,slotP1_subst,slotP2_subst,side0V_slope,side1V_slope,
    side2V_slope]
  rfl

end ConvexUnfolding.SectionI.Reg

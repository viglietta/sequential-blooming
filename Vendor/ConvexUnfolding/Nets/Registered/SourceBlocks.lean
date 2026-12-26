module

public import ConvexUnfolding.Nets.Registered.AnnProof
public import ConvexUnfolding.Nets.Registered.ShadowR

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Source rows as gradient-slot blocks at computed bases

Module `ConvexUnfolding.Nets.Registered.SourceBlocks`.

The source fan `rootedFan r0 r1 previous g gs` is compiled block by block. Block `j` (for a
consecutive gradient pair `g, h`) starts with six constant instructions `g.1, g.2, g.1²+g.2²,
h.1, h.2, h.1²+h.2²` (the gradient slots) and continues with a **fixed** code block: the compiled
templates `normal g` (3 coordinates), `(reflectX (normal g)).x` and `sourcePoint g h` (3
coordinates) with slot `i` read from register `base + min i 5`. The last block has the three slots
of the last gradient and the `normal` template only.

Proved:
* `shiftI`, `compile_shift`, `compileList_shift`: compiling at `base + b` with slots shifted by
  `base` is the base-`b` code with every operand index shifted by `base`
  (the "computed operand bases": the code of a block is a constant list shifted at run time);
* `normalVS`, `sourcePointVS` and their substitution lemmas (`= SourcePlaneLiteral.normal`,
  `sourcePoint`);
* `regBlock_eq`, `finBlock_eq`: block code = constant prefix ++ `relReg.map (shiftI base)`
  (resp. `relFin`), with constants `relReg`, `relFin`, `regRes`, `finRes`, `Lb`;
* **`src_rel`**: running `srcProg base g gs` after any correct node list of length `base` in which
  the triples `r0R r1R prevR` hold `r0 r1 previous` extends the nodes, and the facet register
  quadruples `srcRegs base r0R r1R prevR g gs` are `FacetIdx`-related to
  `rootedFan r0 r1 previous g gs`, provided `ReferenceOrder y g gs` (adjacent `y`-gradients differ).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node instruction)
open ConvexUnfolding.SectionC.AnalyticCircuit (annotate)
open ConvexUnfolding.SectionC.SourceFanGeometry (Gradient)

/-! ## Shifting operand indices -/

def shiftI (k : Nat) : Instruction → Instruction
  | .constant q => .constant q
  | .parameter => .parameter
  | .negate a => .negate (k+a)
  | .add a b => .add (k+a) (k+b)
  | .multiply a b => .multiply (k+a) (k+b)
  | .inverse a => .inverse (k+a)

theorem compile_shift (k : Nat) (s : Nat → Nat) : ∀ (t : VExpr) (b : Nat),
    t.compile (fun i => k+s i) (k+b)=((t.compile s b).1.map (shiftI k),k+(t.compile s b).2) := by
  intro t
  induction t with
  | var i => intro b; rfl
  | const q => intro b; rfl
  | param => intro b; rfl
  | neg a ih => intro b; simp only [VExpr.compile,ih,List.map_append,List.length_map]; simp [shiftI,Nat.add_assoc]
  | inv a ih => intro b; simp only [VExpr.compile,ih,List.map_append,List.length_map]; simp [shiftI,Nat.add_assoc]
  | add a c iha ihc =>
    intro b
    simp only [VExpr.compile,iha,List.length_map]
    rw [Nat.add_assoc k b,ihc]
    simp [shiftI,Nat.add_assoc]
  | mul a c iha ihc =>
    intro b
    simp only [VExpr.compile,iha,List.length_map]
    rw [Nat.add_assoc k b,ihc]
    simp [shiftI,Nat.add_assoc]

theorem compileList_shift (k : Nat) (s : Nat → Nat) : ∀ (ts : List VExpr) (b : Nat),
    compileList (fun i => k+s i) ts (k+b)=((compileList s ts b).1.map (shiftI k),
      (compileList s ts b).2.map (k+·)) := by
  intro ts
  induction ts with
  | nil => intro b; rfl
  | cons t ts ih =>
    intro b
    simp only [compileList,compile_shift,List.length_map]
    rw [Nat.add_assoc k b,ih]
    simp

/-! ## Gradient-slot templates -/

def normalVS (a b c : Nat) : V3 :=
  let q := VExpr.var c
  let f := 1-VExpr.param*q/4
  let z := VExpr.param*q*f*f/4
  ⟨VExpr.var a*f/(1+z),VExpr.var b*f/(1+z),(1-z)/(1+z)⟩

def sourcePointVS : V3 := intersectionV (normalVS 0 1 2) (normalVS 3 4 5)

def sqn (g : Gradient) : Rat := g.1*g.1+g.2*g.2

/-- Slot values of a block: `g.1 g.2 |g|² h.1 h.2 |h|²` (later slots repeat the last). -/
def gslots (g h : Gradient) (i : Nat) : Expr :=
  [Expr.const g.1,Expr.const g.2,Expr.const (sqn g),Expr.const h.1,Expr.const h.2,Expr.const (sqn h)].getD i
    (Expr.const (sqn h))

def fslots (g : Gradient) (i : Nat) : Expr :=
  [Expr.const g.1,Expr.const g.2,Expr.const (sqn g)].getD i (Expr.const (sqn g))

theorem normalVS_g (g h : Gradient) : (normalVS 0 1 2).subst (gslots g h)=SectionC.SourcePlaneLiteral.normal g.1 g.2 := rfl
theorem normalVS_h (g h : Gradient) : (normalVS 3 4 5).subst (gslots g h)=SectionC.SourcePlaneLiteral.normal h.1 h.2 := rfl
theorem normalVS_f (g : Gradient) : (normalVS 0 1 2).subst (fslots g)=SectionC.SourcePlaneLiteral.normal g.1 g.2 := rfl

theorem sourcePointVS_subst (g h : Gradient) :
    sourcePointVS.subst (gslots g h)=SectionC.SourcePlaneLiteral.sourcePoint g.1 g.2 h.1 h.2 := by
  rw [sourcePointVS,intersectionV_subst,normalVS_g,normalVS_h]; rfl

/-- Templates of a regular block. -/
def regT : List VExpr :=
  [(normalVS 0 1 2).x,(normalVS 0 1 2).y,(normalVS 0 1 2).z,-(normalVS 0 1 2).x,
   sourcePointVS.x,sourcePointVS.y,sourcePointVS.z]

def finT : List VExpr := [(normalVS 0 1 2).x,(normalVS 0 1 2).y,(normalVS 0 1 2).z]

theorem regT_subst (g h : Gradient) : regT.map (fun t => t.subst (gslots g h))=
    [(SectionC.SourcePlaneLiteral.normal g.1 g.2).x,(SectionC.SourcePlaneLiteral.normal g.1 g.2).y,
     (SectionC.SourcePlaneLiteral.normal g.1 g.2).z,
     (SectionC.SourceFanGeometry.reflectX (SectionC.SourcePlaneLiteral.normal g.1 g.2)).x,
     (SectionC.SourcePlaneLiteral.sourcePoint g.1 g.2 h.1 h.2).x,
     (SectionC.SourcePlaneLiteral.sourcePoint g.1 g.2 h.1 h.2).y,
     (SectionC.SourcePlaneLiteral.sourcePoint g.1 g.2 h.1 h.2).z] := by
  rw [← sourcePointVS_subst g h,← normalVS_g g h]; rfl

theorem finT_subst (g : Gradient) : finT.map (fun t => t.subst (fslots g))=
    [(SectionC.SourcePlaneLiteral.normal g.1 g.2).x,(SectionC.SourcePlaneLiteral.normal g.1 g.2).y,
     (SectionC.SourcePlaneLiteral.normal g.1 g.2).z] := by
  rw [← normalVS_f g]; rfl

/-! ## Blocks -/

def regConsts (g h : Gradient) : List Instruction :=
  [.constant g.1,.constant g.2,.constant (sqn g),.constant h.1,.constant h.2,.constant (sqn h)]

def finConsts (g : Gradient) : List Instruction := [.constant g.1,.constant g.2,.constant (sqn g)]

/-- Relative code and result registers (constants). -/
def relReg : List Instruction := (compileList (fun i => min i 5) regT 6).1
def regRes : List Nat := (compileList (fun i => min i 5) regT 6).2
def relFin : List Instruction := (compileList (fun i => min i 2) finT 3).1
def finRes : List Nat := (compileList (fun i => min i 2) finT 3).2

/-- Length of a regular block. -/
def Lb : Nat := 6+relReg.length

def regBlock (base : Nat) (g h : Gradient) : List Instruction := regConsts g h++relReg.map (shiftI base)
def finBlock (base : Nat) (g : Gradient) : List Instruction := finConsts g++relFin.map (shiftI base)

theorem regBlock_eq (base : Nat) (g h : Gradient) :
    regBlock base g h=regConsts g h++(compileList (fun i => base+min i 5) regT (base+6)).1 := by
  rw [compileList_shift]; rfl

theorem regRes_eq (base : Nat) :
    (compileList (fun i => base+min i 5) regT (base+6)).2=regRes.map (base+·) := by
  rw [compileList_shift]; rfl

theorem finBlock_eq (base : Nat) (g : Gradient) :
    finBlock base g=finConsts g++(compileList (fun i => base+min i 2) finT (base+3)).1 := by
  rw [compileList_shift]; rfl

theorem finRes_eq (base : Nat) :
    (compileList (fun i => base+min i 2) finT (base+3)).2=finRes.map (base+·) := by
  rw [compileList_shift]; rfl

/-- The source program from `base`. -/
def srcProg (base : Nat) (g : Gradient) : List Gradient → List Instruction
  | [] => finBlock base g
  | h::hs => regBlock base g h++srcProg (base+Lb) h hs

def shiftT (base : Nat) (rs : List Nat) (a b c : Nat) : R3 := (base+rs.getD a 0,base+rs.getD b 0,base+rs.getD c 0)

/-- The facet register quadruples of the source fan. -/
def srcRegs (base : Nat) (r0R r1R prevR : R3) : Nat → List (R3 × R3 × R3 × R3)
  | 0 => [(r0R,r1R,prevR,shiftT base finRes 0 1 2)]
  | k+1 =>
    (prevR,r0R,shiftT base regRes 4 5 6,shiftT base regRes 0 1 2)::
    (r1R,prevR,shiftT base regRes 4 5 6,shiftT base regRes 3 1 2)::
    srcRegs (base+Lb) r0R r1R (shiftT base regRes 4 5 6) k

theorem compileList_res_length (s : Nat → Nat) : ∀ (ts : List VExpr) (b : Nat),
    (compileList s ts b).2.length=ts.length := by
  intro ts
  induction ts with
  | nil => intro b; rfl
  | cons t ts ih => intro b; simp [compileList,ih]

theorem getD_map_add (l : List Nat) (b k : Nat) (hk : k<l.length) :
    (l.map (b+·)).getD k 0=b+l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]

theorem finRes_length : finRes.length=3 := by simp [finRes,compileList_res_length,finT]
theorem regRes_length : regRes.length=7 := by simp [regRes,compileList_res_length,regT]

/-! ## Running blocks -/

theorem run_consts : ∀ (qs : List Rat) (nodes : List Node),
    SectionC.CircuitProgram.run nodes (qs.map Instruction.constant)=
      some (nodes++qs.map fun q => (⟨.const q,SectionC.AnalyticCircuit.Annotation.constant q⟩ : Node)) := by
  intro qs
  induction qs with
  | nil => intro nodes; simp [SectionC.CircuitProgram.run]
  | cons q qs ih =>
    intro nodes
    simp only [List.map_cons,SectionC.CircuitProgram.run,instruction,Option.bind_eq_bind,Option.bind_some]
    rw [ih]; simp

theorem consts_correct (qs : List Rat) :
    ∀ e, e∈qs.map (fun q => (⟨.const q,SectionC.AnalyticCircuit.Annotation.constant q⟩ : Node)) → e.Correct := by
  intro e he
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem idx_const (nodes : List Node) (qs : List Rat) (i : Nat) (hi : i<qs.length) :
    IdxN (nodes++qs.map fun q => (⟨.const q,SectionC.AnalyticCircuit.Annotation.constant q⟩ : Node))
      (nodes.length+i) (Expr.const (qs[i]'hi)) := by
  refine ⟨⟨.const (qs[i]'hi),SectionC.AnalyticCircuit.Annotation.constant (qs[i]'hi)⟩,?_,rfl⟩
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

/-- One compiled template list after a constant prefix, with registers related by `ListRel`. -/
theorem block_correct (qs : List Rat) (k : Nat) (hk : qs.length=k) (ts : List VExpr) (σ : Nat → Expr) (m : Nat)
    (hm : m<qs.length) (hσ : ∀ i, σ i=Expr.const (qs[min i m]'(by omega)))
    (nodes : List Node) (hc : ∀ e, e∈nodes → e.Correct)
    (ha : ∀ t, t∈ts → (annotate (t.subst σ)).isSome) :
    ∃ new, SectionC.CircuitProgram.run nodes (qs.map Instruction.constant++
        (compileList (fun i => nodes.length+min i m) ts (nodes.length+k)).1)=some (nodes++new) ∧
      (∀ e, e∈new → e.Correct) ∧
      ListRel (IdxN (nodes++new)) ((compileList (fun i => nodes.length+min i m) ts (nodes.length+k)).2)
        (ts.map fun t => t.subst σ) := by
  let cn := qs.map fun q => (⟨.const q,SectionC.AnalyticCircuit.Annotation.constant q⟩ : Node)
  have hc1 := all_correct_append hc (consts_correct qs)
  have hslots : ∀ i, IdxN (nodes++cn) (nodes.length+min i m) (σ i) := by
    intro i; rw [hσ i]; exact idx_const nodes qs (min i m) (by omega)
  have hl : (nodes++cn).length=nodes.length+k := by simp [cn,hk]
  obtain ⟨new,hr,hnc,hrel⟩ := compileList_correct (fun i => nodes.length+min i m) σ ts (nodes++cn) hc1
    (fun t _ => allVars_of_forall hslots t) ha
  rw [hl] at hr hrel
  refine ⟨cn++new,?_,all_correct_append (consts_correct qs) hnc,?_⟩
  · rw [run_append,run_consts,Option.bind_some]
    simpa [List.append_assoc] using hr
  · simpa [List.append_assoc] using listRel_map_right (R:=IdxN (nodes++cn++new)) (fun t : VExpr => t.subst σ) hrel

theorem gslots_eq (g h : Gradient) (i : Nat) :
    gslots g h i=Expr.const ([g.1,g.2,sqn g,h.1,h.2,sqn h][min i 5]'(by simp; omega)) := by
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | k+6 => simp [gslots]

theorem fslots_eq (g : Gradient) (i : Nat) :
    fslots g i=Expr.const ([g.1,g.2,sqn g][min i 2]'(by simp; omega)) := by
  match i with
  | 0 => rfl | 1 => rfl | 2 => rfl
  | k+3 => simp [fslots]

theorem src_rel (r0 r1 : E3) (r0R r1R : R3) : ∀ (gs : List Gradient) (y : Rat) (g : Gradient)
    (prev : E3) (prevR : R3) (nodes : List Node),
    (∀ e, e∈nodes → e.Correct) → Idx3 nodes r0R r0 → Idx3 nodes r1R r1 → Idx3 nodes prevR prev →
    SectionC.SourceFanJets.ReferenceOrder y g gs →
    ∃ new, SectionC.CircuitProgram.run nodes (srcProg nodes.length g gs)=some (nodes++new) ∧
      (∀ e, e∈new → e.Correct) ∧
      ListRel (FacetIdx (nodes++new)) (srcRegs nodes.length r0R r1R prevR gs.length)
        (SectionC.SourceRootedFan.rootedFan r0 r1 prev g gs) := by
  intro gs
  induction gs with
  | nil =>
    intro y g prev prevR nodes hc h0 h1 hp _
    have hb := block_correct [g.1,g.2,sqn g] 3 rfl finT (fslots g) 2 (by simp) (fslots_eq g) nodes hc (by
      intro t ht
      have hm : t.subst (fslots g)∈finT.map (fun t => t.subst (fslots g)) := List.mem_map_of_mem ht
      rw [finT_subst] at hm
      have hs := SectionC.SourcePlaneJets.normal_safe g.1 g.2
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with h|h|h <;> rw [h]
      · exact isSome_of_safe hs.1
      · exact isSome_of_safe hs.2.1
      · exact isSome_of_safe hs.2.2)
    obtain ⟨new,hr,hnc,hrel⟩ := hb
    rw [finT_subst,finRes_eq] at hrel
    refine ⟨new,?_,hnc,?_⟩
    · rw [srcProg,finBlock_eq]; exact hr
    · have g' := fun k hk => ListRel.getD_nat hrel k hk
      refine ListRel.cons ⟨h0.extend new,h1.extend new,hp.extend new,?_⟩ ListRel.nil
      refine ⟨?_,?_,?_⟩
      · have := g' 0 (by simp); rw [getD_map_add _ _ _ (by simp [finRes_length]; done)] at this; exact this
      · have := g' 1 (by simp); rw [getD_map_add _ _ _ (by simp [finRes_length]; done)] at this; exact this
      · have := g' 2 (by simp); rw [getD_map_add _ _ _ (by simp [finRes_length]; done)] at this; exact this
  | cons h hs ih =>
    intro y g prev prevR nodes hc h0 h1 hp ho
    have hb := block_correct [g.1,g.2,sqn g,h.1,h.2,sqn h] 6 rfl regT (gslots g h) 5 (by simp) (gslots_eq g h) nodes hc (by
      intro t ht
      have hm : t.subst (gslots g h)∈regT.map (fun t => t.subst (gslots g h)) := List.mem_map_of_mem ht
      rw [regT_subst] at hm
      have hs := SectionC.SourcePlaneJets.normal_safe g.1 g.2
      have hr := SectionC.SourceFanJets.reflectX_safe _ hs
      have hq := SectionC.SourcePlaneJets.sourcePoint_safe g.1 g.2 h.1 h.2 ho.1
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with h|h|h|h|h|h|h <;> rw [h]
      · exact isSome_of_safe hs.1
      · exact isSome_of_safe hs.2.1
      · exact isSome_of_safe hs.2.2
      · exact isSome_of_safe hr.1
      · exact isSome_of_safe hq.1
      · exact isSome_of_safe hq.2.1
      · exact isSome_of_safe hq.2.2)
    obtain ⟨new1,hr1,hnc1,hrel1⟩ := hb
    rw [regT_subst,regRes_eq] at hrel1
    have g' := fun k hk => ListRel.getD_nat hrel1 k hk
    have hq : Idx3 (nodes++new1) (shiftT nodes.length regRes 4 5 6)
        (SectionC.SourcePlaneLiteral.sourcePoint g.1 g.2 h.1 h.2) := by
      refine ⟨?_,?_,?_⟩
      · have := g' 4 (by simp); rw [getD_map_add _ _ _ (by simp [regRes_length]; done)] at this; exact this
      · have := g' 5 (by simp); rw [getD_map_add _ _ _ (by simp [regRes_length]; done)] at this; exact this
      · have := g' 6 (by simp); rw [getD_map_add _ _ _ (by simp [regRes_length]; done)] at this; exact this
    have hn : Idx3 (nodes++new1) (shiftT nodes.length regRes 0 1 2) (SectionC.SourcePlaneLiteral.normal g.1 g.2) := by
      refine ⟨?_,?_,?_⟩
      · have := g' 0 (by simp); rw [getD_map_add _ _ _ (by simp [regRes_length]; done)] at this; exact this
      · have := g' 1 (by simp); rw [getD_map_add _ _ _ (by simp [regRes_length]; done)] at this; exact this
      · have := g' 2 (by simp); rw [getD_map_add _ _ _ (by simp [regRes_length]; done)] at this; exact this
    have hnr : Idx3 (nodes++new1) (shiftT nodes.length regRes 3 1 2)
        (SectionC.SourceFanGeometry.reflectX (SectionC.SourcePlaneLiteral.normal g.1 g.2)) := by
      refine ⟨?_,hn.2.1,hn.2.2⟩
      have := g' 3 (by simp); rw [getD_map_add _ _ _ (by simp [regRes_length]; done)] at this; exact this
    have hlen1 : (nodes++new1).length=nodes.length+Lb := by
      have := run_length _ _ _ hr1
      simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at this ⊢
      have hl : (compileList (fun i => nodes.length+min i 5) regT (nodes.length+6)).1.length=relReg.length := by
        rw [compileList_shift]; simp [relReg]
      simp only [Lb]; omega
    obtain ⟨new2,hr2,hnc2,hrel2⟩ := ih _ h _ _ (nodes++new1) (all_correct_append hc hnc1) (h0.extend new1) (h1.extend new1) hq ho.2.2
    rw [hlen1] at hr2 hrel2
    refine ⟨new1++new2,?_,all_correct_append hnc1 hnc2,?_⟩
    · rw [srcProg,← List.append_assoc,regBlock_eq,run_append,
        show regConsts g h=List.map Instruction.constant [g.1,g.2,sqn g,h.1,h.2,sqn h] from rfl,hr1,Option.bind_some]
      simpa [List.append_assoc] using hr2
    · rw [← List.append_assoc]
      simp only [srcRegs,List.length_cons,SectionC.SourceRootedFan.rootedFan]
      refine ListRel.cons ⟨(hp.extend new1).extend new2,(h0.extend new1).extend new2,hq.extend new2,
        hn.extend new2⟩ (ListRel.cons ⟨(h1.extend new1).extend new2,(hp.extend new1).extend new2,hq.extend new2,
        hnr.extend new2⟩ ?_)
      exact hrel2

end ConvexUnfolding.SectionI.Reg

module

public import ConvexUnfolding.Nets.Registered.ShadowAnn

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Relief as a 13th template slot: the input-independent shadow history

Module `ConvexUnfolding.Nets.Registered.ShadowR`.

The birth templates of `ConvexUnfolding.Nets.Registered.Templates` contain the relief `R` of a step as `const R` leaves, so
their compiled code depends on the relief value. Here `R` becomes slot `12`:
* `scalarVR`, `apexVR`, `birthTemplatesR b0 b1 b2`: the same formulas with the relief leaf replaced
  by `var 12` (`r : VExpr`);
* `extR σ R`: the substitution `σ` extended by `12 ↦ const R`;
* `birthTemplatesR_subst`: `(birthTemplatesR b.b0 b.b1 b.b2).map (·.subst (extR σ b.relief)) =
  (birthTemplates b).map (·.subst σ)` (definitional);
* `sCore S a b0 b1 b2`: the store update and the compiled block of one birth. It reads only
  `S.points`, `S.normals` and `S.prog.length`, and does **not** depend on the relief;
* `sStepR S o`: emits `.constant o.birth.relief` and then the block of `sCore` (whose slot `12` is
  that constant register);
* **`sStepR_rel`** / **`sHistoryR_rel`**: the analogues of `sStep_rel`/`sHistory_rel` (`SRel` is
  preserved under `StepAnn`/`HistAnn`);
* `sBlocks`: the list of blocks along a history, and `sHistoryR_prog`: the final program is
  `S.prog ++ flatMap (fun (R, B) => .constant R :: B) (reliefs.zip blocks)`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node instruction)
open ConvexUnfolding.SectionC.AnalyticCircuit (annotate)
open ConvexUnfolding.SectionC.HistoryPlan (Labels Address)
open ConvexUnfolding.SectionC.KeyedInterpreter (State Operation step history emitNormals)

/-! ## Templates with the relief slot -/

def scalarVR (beta : Rat) (r A : VExpr) (n e : V3) : VSide :=
  let u := VExpr.param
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

theorem scalarVR_const (beta R : Rat) (A : VExpr) (n e : V3) :
    scalarVR beta (.const R) A n e=scalarV beta R A n e := rfl

def slotR : VExpr := .var 12

def side0VR (b0 : Rat) : VSide := scalarVR b0 slotR areaV slotN (slotP2.sub slotP1)
def side1VR (b1 : Rat) : VSide := scalarVR b1 slotR areaV slotN (slotP0.sub slotP2)
def side2VR (b2 : Rat) : VSide := scalarVR b2 slotR areaV slotN (slotP1.sub slotP0)

def apexVR (p0 p1 p2 : V3) (s0 s1 s2 r : VExpr) : V3 :=
  let S := inverseSumV s0 s1 s2
  let l0 := weightV s0 S
  let l1 := weightV s1 S
  let l2 := weightV s2 S
  ⟨coordinateV l0 l1 l2 p0.x p1.x p2.x+0,
   coordinateV l0 l1 l2 p0.y p1.y p2.y+0,
   coordinateV l0 l1 l2 p0.z p1.z p2.z+r/S⟩

def birthPointVR (b0 b1 b2 : Rat) : V3 :=
  apexVR slotP0 slotP1 slotP2 (side0VR b0).slope (side1VR b1).slope (side2VR b2).slope slotR

/-- The 12 birth templates with the relief in slot 12. -/
def birthTemplatesR (b0 b1 b2 : Rat) : List VExpr :=
  [(birthPointVR b0 b1 b2).x,(birthPointVR b0 b1 b2).y,(birthPointVR b0 b1 b2).z,
   (side0VR b0).normal.x,(side0VR b0).normal.y,(side0VR b0).normal.z,
   (side1VR b1).normal.x,(side1VR b1).normal.y,(side1VR b1).normal.z,
   (side2VR b2).normal.x,(side2VR b2).normal.y,(side2VR b2).normal.z]

/-- `σ` extended by `12 ↦ const R`. -/
def extR (σ : Nat → Expr) (R : Rat) (i : Nat) : Expr := if i=12 then .const R else σ i

theorem birthTemplatesR_subst (σ : Nat → Expr) (b : Birth) :
    (birthTemplatesR b.b0 b.b1 b.b2).map (fun t => t.subst (extR σ b.relief))=
      (birthTemplates b).map (fun t => t.subst σ) := rfl

/-! ## Shadow step with the relief register -/

/-- Slots: the 12 parent registers, and `base` (the relief register) for slot 12. -/
def slotsR (r0 r1 r2 rn : R3) (base i : Nat) : Nat := if i=12 then base else slotsOf r0 r1 r2 rn i

/-- Store update and compiled block of one birth (relief-free). -/
def sCore (S : SState) (a : Address) (b0 b1 b2 : Rat) :
    Option ((Nat → Option R3) × (Labels → Option R3) × List Instruction) := do
  let r0 ← S.points a.parent.1
  let r1 ← S.points a.parent.2.1
  let r2 ← S.points a.parent.2.2
  let rn ← S.normals a.parent
  let c := compileList (slotsR r0 r1 r2 rn S.prog.length) (birthTemplatesR b0 b1 b2) (S.prog.length+1)
  return (sPut S.points a.vertex (triple c.2 0),
    sEmit S.normals a.parent a.vertex (triple c.2 3) (triple c.2 6) (triple c.2 9),c.1)

def sStepR (S : SState) (o : Operation) : Option SState :=
  (sCore S o.address o.birth.b0 o.birth.b1 o.birth.b2).map fun t =>
    ⟨t.1,t.2.1,S.prog++(.constant o.birth.relief::t.2.2)⟩

def sHistoryR : SState → List Operation → Option SState
  | S,[] => some S
  | S,o::os => do sHistoryR (← sStepR S o) os

theorem listRel_map_right {α β γ : Type} {R : α → γ → Prop} (F : β → γ) :
    ∀ {as : List α} {bs : List β}, ListRel (fun a b => R a (F b)) as bs → ListRel R as (bs.map F)
  | _,_,.nil => .nil
  | _,_,.cons h t => .cons h (listRel_map_right F t)

theorem sStepR_rel {nodes : List Node} {S : SState} {st st' : State} {o : Operation}
    (hrel : SRel nodes S st) (hstep : step st o=some st') (hann : StepAnn st o) :
    ∃ S' nodes', sStepR S o=some S' ∧ SRel nodes' S' st' := by
  obtain ⟨hrun,hcor,hpts,hnor⟩ := hrel
  unfold step at hstep
  obtain ⟨p0,hp0,hstep⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨p1,hp1,hstep⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨p2,hp2,hstep⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨n,hn,hstep⟩ := Option.bind_eq_some_iff.mp hstep
  have hst' := (Option.some.inj hstep).symm
  obtain ⟨r0,hr0,i0⟩ := lookup_rel (hpts _) hp0
  obtain ⟨r1,hr1,i1⟩ := lookup_rel (hpts _) hp1
  obtain ⟨r2,hr2,i2⟩ := lookup_rel (hpts _) hp2
  obtain ⟨rn,hrn,i3⟩ := lookup_rel (hnor _) hn
  let f : EFacet := ⟨p0,p1,p2,n⟩
  let R := o.birth.relief
  have hslots := slots_rep i0 i1 i2 i3
  have hlen := run_length _ _ _ hrun
  simp only [List.length_nil,Nat.zero_add] at hlen
  -- the relief register
  let nR : Node := ⟨.const R,SectionC.AnalyticCircuit.Annotation.constant R⟩
  have hrun1 : SectionC.CircuitProgram.run [] (S.prog++[.constant R])=some (nodes++[nR]) :=
    run_snoc _ _ _ _ nR hrun rfl
  have hcor1 : ∀ e, e∈nodes++[nR] → e.Correct :=
    all_correct_append hcor (by intro e he; simp at he; subst he; rfl)
  have hslotsR : ∀ i, IdxN (nodes++[nR]) (slotsR r0 r1 r2 rn S.prog.length i) (extR (facetSlots f) R i) := by
    intro i
    by_cases hi : i=12
    · subst hi
      simp only [slotsR,extR,ite_true]
      rw [← hlen]; exact ⟨nR,idx_last _ _,rfl⟩
    · simp only [slotsR,extR,hi,ite_false]
      exact idx_extend (hslots i) _
  have hsub := birthTemplatesR_subst (facetSlots f) o.birth
  have hann' : ∀ t, t∈birthTemplatesR o.birth.b0 o.birth.b1 o.birth.b2 →
      (annotate (t.subst (extR (facetSlots f) R))).isSome := by
    intro t ht
    have hm : t.subst (extR (facetSlots f) R)∈(birthTemplates o.birth).map (fun t => t.subst (facetSlots f)) := by
      rw [← hsub]; exact List.mem_map_of_mem ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
    rw [← he]
    exact hann p0 p1 p2 n hp0 hp1 hp2 hn u hu
  have hlen1 : (nodes++[nR]).length=S.prog.length+1 := by simp [hlen]
  obtain ⟨new,hrun',hcor',hlist⟩ := compileList_correct (slotsR r0 r1 r2 rn S.prog.length)
    (extR (facetSlots f) R) (birthTemplatesR o.birth.b0 o.birth.b1 o.birth.b2) (nodes++[nR]) hcor1
    (fun t _ => allVars_of_forall hslotsR t) hann'
  rw [hlen1] at hrun' hlist
  generalize hc : compileList (slotsR r0 r1 r2 rn S.prog.length) (birthTemplatesR o.birth.b0 o.birth.b1 o.birth.b2)
    (S.prog.length+1)=c at hrun' hlist
  have hlist2 := listRel_map_right (R:=IdxN (nodes++[nR]++new)) (fun (t : VExpr) => t.subst (extR (facetSlots f) R)) hlist
  rw [hsub,birthTemplates_subst] at hlist2
  have g := fun k hk => ListRel.getD_nat hlist2 k hk
  have hP : Idx3 (nodes++[nR]++new) (triple c.2 0) (SectionC.LiteralStellarBirth.birthPoint f o.birth) :=
    ⟨g 0 (by simp),g 1 (by simp),g 2 (by simp)⟩
  have hN0 : Idx3 (nodes++[nR]++new) (triple c.2 3) ((SectionC.LiteralStellarBirth.side0 f o.birth).normal) :=
    ⟨g 3 (by simp),g 4 (by simp),g 5 (by simp)⟩
  have hN1 : Idx3 (nodes++[nR]++new) (triple c.2 6) ((SectionC.LiteralStellarBirth.side1 f o.birth).normal) :=
    ⟨g 6 (by simp),g 7 (by simp),g 8 (by simp)⟩
  have hN2 : Idx3 (nodes++[nR]++new) (triple c.2 9) ((SectionC.LiteralStellarBirth.side2 f o.birth).normal) :=
    ⟨g 9 (by simp),g 10 (by simp),g 11 (by simp)⟩
  refine ⟨⟨sPut S.points o.address.vertex (triple c.2 0),
    sEmit S.normals o.address.parent o.address.vertex (triple c.2 3) (triple c.2 6) (triple c.2 9),
    S.prog++(.constant R::c.1)⟩,nodes++[nR]++new,?_,?_⟩
  · simp [sStepR,sCore,hr0,hr1,hr2,hrn,hc,R]
  · subst hst'
    have ext := fun (v : Option R3) (w : Option E3) (h : OptRel (Idx3 nodes) v w) =>
      OptRel.mono (fun a b h => (Idx3.extend (Idx3.extend h [nR]) new)) h
    refine ⟨?_,all_correct_append hcor1 hcor',?_,?_⟩
    · show SectionC.CircuitProgram.run [] (S.prog++(.constant R::c.1))=some (nodes++[nR]++new)
      rw [show S.prog++(.constant R::c.1)=(S.prog++[.constant R])++c.1 by simp,run_append,hrun1,
        Option.bind_some]
      exact hrun'
    · exact putPoint_rel (fun v => ext _ _ (hpts v)) _ _ _ hP
    · show ∀ q, OptRel (Idx3 (nodes++[nR]++new)) (sEmit S.normals o.address.parent o.address.vertex
        (triple c.2 3) (triple c.2 6) (triple c.2 9) q) (emitNormals st.normals o.address.parent
        o.address.vertex f o.birth q)
      unfold sEmit emitNormals
      exact putNormal_rel (putNormal_rel (putNormal_rel (putNormal_rel
        (fun q => ext _ _ (hnor q)) _ none none trivial)
        _ (some (triple c.2 3)) (some _) hN0) _ (some (triple c.2 6)) (some _) hN1)
        _ (some (triple c.2 9)) (some _) hN2

theorem sHistoryR_rel : ∀ (os : List Operation) {nodes : List Node} {S : SState} {st st' : State},
    SRel nodes S st → history st os=some st' → HistAnn st os →
      ∃ S' nodes', sHistoryR S os=some S' ∧ SRel nodes' S' st' := by
  intro os
  induction os with
  | nil =>
    intro nodes S st st' hrel hh _
    simp [history] at hh; subst hh
    exact ⟨S,nodes,rfl,hrel⟩
  | cons o os ih =>
    intro nodes S st st' hrel hh hann
    unfold history at hh
    obtain ⟨st1,hs1,hh⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨S1,nodes1,hS1,hrel1⟩ := sStepR_rel hrel hs1 hann.1
    obtain ⟨S',nodes',hS',hrel'⟩ := ih hrel1 hh (hann.2 st1 hs1)
    exact ⟨S',nodes',by simp [sHistoryR,hS1,hS'],hrel'⟩

/-! ## The blocks of a history -/

/-- The relief-free blocks along a history. -/
def sBlocks : SState → List Operation → Option (List (List Instruction))
  | _,[] => some []
  | S,o::os => do
    let t ← sCore S o.address o.birth.b0 o.birth.b1 o.birth.b2
    let bs ← sBlocks ⟨t.1,t.2.1,S.prog++(.constant o.birth.relief::t.2.2)⟩ os
    return t.2.2::bs

/-- Emission of reliefs and blocks. -/
def emitR (rs : List Rat) (bs : List (List Instruction)) : List Instruction :=
  (rs.zip bs).flatMap fun p => .constant p.1::p.2

theorem sHistoryR_prog : ∀ (os : List Operation) (S S' : SState), sHistoryR S os=some S' →
    ∃ bs, sBlocks S os=some bs ∧ bs.length=os.length ∧
      S'.prog=S.prog++emitR (os.map fun o => o.birth.relief) bs := by
  intro os
  induction os with
  | nil => intro S S' h; simp [sHistoryR] at h; subst h; exact ⟨[],rfl,rfl,by simp [emitR]⟩
  | cons o os ih =>
    intro S S' h
    unfold sHistoryR at h
    obtain ⟨S1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    unfold sStepR at h1
    obtain ⟨t,ht,h1⟩ := Option.map_eq_some_iff.mp h1
    subst h1
    obtain ⟨bs,hbs,hl,hp⟩ := ih _ _ h
    refine ⟨t.2.2::bs,by simp [sBlocks,ht,hbs],by simp [hl],?_⟩
    rw [hp]
    simp [emitR,List.zip,List.flatMap_cons]

end ConvexUnfolding.SectionI.Reg

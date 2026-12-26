module

public import ConvexUnfolding.Nets.Registered.ShadowR
public import ConvexUnfolding.Polyhedron.Generator.ReferenceOrderData
public import ConvexUnfolding.Polyhedron.Source.SourceReferenceSplice

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The fixed history is input-independent: relabelling and relief independence

Module `ConvexUnfolding.Nets.Registered.Relabel`.

`Relab f S S'` says that the shadow state `S'` is `S` with vertex labels renamed by `f`
(`S'.points (f v) = S.points v`, `S'.normals (mapLabels f q) = S.normals q`, same program). For a
renaming with a left inverse (`sourceShift n` has `unshift n`), proved:
* `sCore_relab`, `sBlocks_relab`, `sHistoryR_relab`: the shadow step commutes with renaming the
  operations (`renameOperation f`): **the compiled blocks are identical** and the stores are renamed;
* `relab_S0`: `Relab (sourceShift n) (S0 0) (S0 n)`;
* `sBlocks_same`, `sHistoryR_same`: blocks and final stores depend on the operations only through
  their skeleton (address and the three barycentric coefficients), not on the reliefs;
* constants `baseOps`, `baseBlocks`, `fixedRegs`, `histLen` (Lean terms, never evaluated);
* **`hist_structure`**: if the shadow history at source size `n` with reliefs `relief` succeeds with
  state `S1`, then `S1.prog = program ++ emitR ((range 887).map relief) baseBlocks`, and
  `sReadFaces S1 (fixedLabels n)` equals the constant read of the base history.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.HistoryPlan (Labels Address mapLabels relabelAddress)
open ConvexUnfolding.SectionC.KeyedInterpreter (Operation SameFace corners)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)

/-! ## Renaming -/

def Relab (f : Nat → Nat) (S S' : SState) : Prop :=
  S'.prog=S.prog ∧ (∀ v, S'.points (f v)=S.points v) ∧ ∀ q, S'.normals (mapLabels f q)=S.normals q

theorem sameFace_map {f g : Nat → Nat} (hg : ∀ v, g (f v)=v) (q k : Labels) :
    SameFace (mapLabels f q) (mapLabels f k) ↔ SameFace q k := by
  have hc : ∀ l : Labels, corners (mapLabels f l)=(corners l).map f := fun _ => rfl
  have hid : ∀ l : List Nat, (l.map f).map g=l := by
    intro l; rw [List.map_map]; exact List.map_id'' (fun v => hg v) l
  unfold SameFace
  rw [hc,hc]
  constructor
  · intro h; have := h.map g; rwa [hid,hid] at this
  · intro h; exact h.map f

theorem inj_of_left {f g : Nat → Nat} (hg : ∀ v, g (f v)=v) {u v : Nat} (h : f u=f v) : u=v := by
  rw [← hg u,← hg v,h]

theorem sPut_relab {f g : Nat → Nat} (hg : ∀ v, g (f v)=v) {P P' : Nat → Option R3}
    (h : ∀ u, P' (f u)=P u) (v : Nat) (r : R3) : ∀ u, sPut P' (f v) r (f u)=sPut P v r u := by
  intro u
  simp only [sPut]
  by_cases he : u=v
  · subst he; simp
  · have : f u≠f v := fun h' => he (inj_of_left hg h')
    simp [he,this,h]

theorem sPutN_relab {f g : Nat → Nat} (hg : ∀ v, g (f v)=v) {N N' : Labels → Option R3}
    (h : ∀ q, N' (mapLabels f q)=N q) (k : Labels) (r : Option R3) :
    ∀ q, sPutN N' (mapLabels f k) r (mapLabels f q)=sPutN N k r q := by
  intro q
  simp only [sPutN]
  by_cases he : SameFace q k
  · simp [he,(sameFace_map hg q k).mpr he]
  · have : ¬SameFace (mapLabels f q) (mapLabels f k) := fun h' => he ((sameFace_map hg q k).mp h')
    simp [he,this,h]

theorem sEmit_relab {f g : Nat → Nat} (hg : ∀ v, g (f v)=v) {N N' : Labels → Option R3}
    (h : ∀ q, N' (mapLabels f q)=N q) (p : Labels) (v : Nat) (t0 t1 t2 : R3) :
    ∀ q, sEmit N' (mapLabels f p) (f v) t0 t1 t2 (mapLabels f q)=sEmit N p v t0 t1 t2 q := by
  unfold sEmit
  exact sPutN_relab hg (sPutN_relab hg (sPutN_relab hg (sPutN_relab hg h _ _) (p.2.1,p.2.2,v) _)
    (p.2.2,p.1,v) _) (p.1,p.2.1,v) _

/-- Relation of two core results: same block, renamed stores. -/
def CoreRel (f : Nat → Nat) (t t' : (Nat → Option R3) × (Labels → Option R3) × List Instruction) : Prop :=
  t'.2.2=t.2.2 ∧ (∀ u, t'.1 (f u)=t.1 u) ∧ ∀ q, t'.2.1 (mapLabels f q)=t.2.1 q

theorem sCore_relab {f g : Nat → Nat} (hg : ∀ v, g (f v)=v) {S S' : SState} (h : Relab f S S')
    (a : Address) (b0 b1 b2 : Rat) :
    OptRel (CoreRel f) (sCore S a b0 b1 b2) (sCore S' (relabelAddress f a) b0 b1 b2) := by
  obtain ⟨hp,hP,hN⟩ := h
  have e0 : S'.points (relabelAddress f a).parent.1=S.points a.parent.1 := hP _
  have e1 : S'.points (relabelAddress f a).parent.2.1=S.points a.parent.2.1 := hP _
  have e2 : S'.points (relabelAddress f a).parent.2.2=S.points a.parent.2.2 := hP _
  have e3 : S'.normals (relabelAddress f a).parent=S.normals a.parent := hN _
  unfold sCore
  rw [e0,e1,e2,e3,hp]
  cases S.points a.parent.1 <;> cases S.points a.parent.2.1 <;> cases S.points a.parent.2.2 <;>
    cases S.normals a.parent <;> simp only [Option.bind_none,Option.bind_some,OptRel] <;> try trivial
  refine ⟨rfl,?_,?_⟩
  · exact sPut_relab hg hP _ _
  · exact sEmit_relab hg hN _ _ _ _ _

theorem sBlocks_relab {f g : Nat → Nat} (hg : ∀ v, g (f v)=v) :
    ∀ (os : List Operation) (S S' : SState), Relab f S S' →
      sBlocks S' (os.map (SectionC.FaceRenaming.renameOperation f))=sBlocks S os := by
  intro os
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro S S' h
    have hc := sCore_relab hg h o.address o.birth.b0 o.birth.b1 o.birth.b2
    simp only [List.map_cons,sBlocks]
    show (sCore S' (relabelAddress f o.address) o.birth.b0 o.birth.b1 o.birth.b2).bind _=_
    revert hc
    cases sCore S o.address o.birth.b0 o.birth.b1 o.birth.b2 <;>
      cases sCore S' (relabelAddress f o.address) o.birth.b0 o.birth.b1 o.birth.b2 <;>
      intro hc <;> simp only [OptRel] at hc
    · rfl
    · rename_i t t'
      obtain ⟨hb,hP,hN⟩ := hc
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [ih ⟨t.1,t.2.1,S.prog++(.constant o.birth.relief::t.2.2)⟩
        ⟨t'.1,t'.2.1,S'.prog++(.constant (SectionC.FaceRenaming.renameOperation f o).birth.relief::t'.2.2)⟩
        ⟨by rw [h.1,hb]; rfl,hP,hN⟩,hb]

theorem sHistoryR_relab {f g : Nat → Nat} (hg : ∀ v, g (f v)=v) :
    ∀ (os : List Operation) (S S' : SState), Relab f S S' →
      OptRel (Relab f) (sHistoryR S os) (sHistoryR S' (os.map (SectionC.FaceRenaming.renameOperation f))) := by
  intro os
  induction os with
  | nil => intro S S' h; exact h
  | cons o os ih =>
    intro S S' h
    have hc := sCore_relab hg h o.address o.birth.b0 o.birth.b1 o.birth.b2
    simp only [List.map_cons,sHistoryR,sStepR,SectionC.FaceRenaming.renameOperation]
    revert hc
    cases sCore S o.address o.birth.b0 o.birth.b1 o.birth.b2 <;>
      cases sCore S' (relabelAddress f o.address) o.birth.b0 o.birth.b1 o.birth.b2 <;>
      intro hc <;> simp only [OptRel] at hc
    · simp only [Option.map_none,Option.bind_none,Option.bind_eq_bind]; trivial
    · rename_i t t'
      obtain ⟨hb,hP,hN⟩ := hc
      simp only [Option.map_some,Option.bind_some,Option.bind_eq_bind]
      exact ih ⟨t.1,t.2.1,S.prog++(.constant o.birth.relief::t.2.2)⟩
        ⟨t'.1,t'.2.1,S'.prog++(.constant o.birth.relief::t'.2.2)⟩ ⟨by rw [h.1,hb],hP,hN⟩

theorem sReadFaces_relab {f : Nat → Nat} {S S' : SState} (h : Relab f S S') :
    ∀ qs : List Labels, sReadFaces S' (qs.map (mapLabels f))=sReadFaces S qs := by
  intro qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have e : sReadFacet S' (mapLabels f q)=sReadFacet S q := by
      simp only [sReadFacet]
      rw [show S'.points (mapLabels f q).1=S.points q.1 from h.2.1 _,
        show S'.points (mapLabels f q).2.1=S.points q.2.1 from h.2.1 _,
        show S'.points (mapLabels f q).2.2=S.points q.2.2 from h.2.1 _,h.2.2 q]
    simp only [List.map_cons,sReadFaces,e,ih]

theorem sReadFaces_congr {S S' : SState} (h1 : S.points=S'.points) (h2 : S.normals=S'.normals) :
    ∀ qs : List Labels, sReadFaces S qs=sReadFaces S' qs := by
  intro qs
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [sReadFaces,sReadFacet,h1,h2,ih]

/-! ## The initial store -/

def unshift (n v : Nat) : Nat := if v<285 then v else v-n

theorem unshift_shift (n v : Nat) : unshift n (sourceShift n v)=v := by
  unfold unshift sourceShift
  by_cases h : v<285
  · simp [h]
  · simp [h]; omega

theorem shift0 (v : Nat) : sourceShift 0 v=v := by unfold sourceShift; split <;> rfl

theorem mapLabels_shift0 (q : Labels) : mapLabels (sourceShift 0) q=q := by
  simp [mapLabels,shift0]

theorem sTable_relab {f g : Nat → Nat} (hg : ∀ v, g (f v)=v) :
    ∀ (cs : List (Labels × R3)) (q : Labels),
      sTable (cs.map fun c => (mapLabels f c.1,c.2)) (mapLabels f q)=sTable cs q := by
  intro cs q
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,sTable]
    rw [ih]
    by_cases he : SameFace q c.1
    · simp [he,(sameFace_map hg q c.1).mpr he]
    · have : ¬SameFace (mapLabels f q) (mapLabels f c.1) := fun h' => he ((sameFace_map hg q c.1).mp h')
      simp [he,this]

theorem relab_S0 (n : Nat) : Relab (sourceShift n) (S0 0) (S0 n) := by
  refine ⟨rfl,?_,?_⟩
  · intro v
    simp only [S0,sPoints0,sourceShift]
    by_cases h : v<285
    · have h1 : ¬(285+n≤v ∧ v<289+n) := by omega
      have h2 : ¬(285+0≤v ∧ v<289+0) := by omega
      simp [h,h1,h2]
    · have h3 : ¬v+n<10 := by omega
      have h4 : ¬v<10 := by omega
      by_cases h5 : v<289
      · have h6 : 285+n≤v+n ∧ v+n<289+n := by omega
        have h7 : 285+0≤v ∧ v<289+0 := by omega
        have h8 : v+n-275-n=v-275-0 := by omega
        simp [h,h3,h4,h6,h7,h8]
      · have h6 : ¬(285+n≤v+n ∧ v+n<289+n) := by omega
        have h7 : ¬(285+0≤v ∧ v<289+0) := by omega
        simp [h,h3,h4,h6,h7]
  · intro q
    have e : sCells0 n=(sCells0 0).map fun c => (mapLabels (sourceShift n) c.1,c.2) := by
      simp only [sCells0,List.map_map]
      congr 1
      funext p
      simp [mapLabels_shift0]
    simp only [S0]
    rw [e]
    exact sTable_relab (unshift_shift n) _ q

/-! ## Relief independence -/

def skel (o : Operation) : Address × Rat × Rat × Rat := (o.address,o.birth.b0,o.birth.b1,o.birth.b2)

def Same (S S' : SState) : Prop := S.points=S'.points ∧ S.normals=S'.normals ∧ S.prog.length=S'.prog.length

theorem sCore_same {S S' : SState} (h : Same S S') (a : Address) (b0 b1 b2 : Rat) :
    sCore S a b0 b1 b2=sCore S' a b0 b1 b2 := by
  obtain ⟨h1,h2,h3⟩ := h
  unfold sCore; rw [h1,h2,h3]

theorem sBlocks_same : ∀ (os os' : List Operation), os.map skel=os'.map skel →
    ∀ (S S' : SState), Same S S' → sBlocks S os=sBlocks S' os' := by
  intro os
  induction os with
  | nil => intro os' h _ _ _; cases os' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons o os ih =>
    intro os' h S S' hs
    cases os' with
    | nil => simp at h
    | cons o' os' =>
      simp only [List.map_cons,List.cons.injEq,skel,Prod.mk.injEq] at h
      obtain ⟨⟨ha,hb0,hb1,hb2⟩,ht⟩ := h
      simp only [sBlocks]
      rw [sCore_same hs,ha,hb0,hb1,hb2]
      cases sCore S' o'.address o'.birth.b0 o'.birth.b1 o'.birth.b2 with
      | none => rfl
      | some t =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        rw [ih os' ht ⟨t.1,t.2.1,S.prog++(.constant o.birth.relief::t.2.2)⟩
          ⟨t.1,t.2.1,S'.prog++(.constant o'.birth.relief::t.2.2)⟩ ⟨rfl,rfl,by simp [hs.2.2]⟩]

theorem sHistoryR_same : ∀ (os os' : List Operation), os.map skel=os'.map skel →
    ∀ (S S' : SState), Same S S' → OptRel Same (sHistoryR S os) (sHistoryR S' os') := by
  intro os
  induction os with
  | nil => intro os' h S S' hs; cases os' with
    | nil => exact hs
    | cons _ _ => simp at h
  | cons o os ih =>
    intro os' h S S' hs
    cases os' with
    | nil => simp at h
    | cons o' os' =>
      simp only [List.map_cons,List.cons.injEq,skel,Prod.mk.injEq] at h
      obtain ⟨⟨ha,hb0,hb1,hb2⟩,ht⟩ := h
      simp only [sHistoryR,sStepR]
      rw [sCore_same hs,ha,hb0,hb1,hb2]
      cases sCore S' o'.address o'.birth.b0 o'.birth.b1 o'.birth.b2 with
      | none => trivial
      | some t =>
        simp only [Option.map_some,Option.bind_some,Option.bind_eq_bind]
        exact ih os' ht ⟨t.1,t.2.1,S.prog++(.constant o.birth.relief::t.2.2)⟩
          ⟨t.1,t.2.1,S'.prog++(.constant o'.birth.relief::t.2.2)⟩ ⟨rfl,rfl,by simp [hs.2.2]⟩

theorem operations_skel (cs : List SectionC.HistoryPlan.Coefficients) (r r' : Nat → Rat) :
    ∀ (k : Nat) (rs : List SectionC.HistoryPlan.Recipe),
      (SectionC.KeyedInterpreter.operations cs r k rs).map skel=
        (SectionC.KeyedInterpreter.operations cs r' k rs).map skel := by
  intro k rs
  induction rs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [SectionC.KeyedInterpreter.operations,List.map_cons,ih]
    rfl

theorem operations_reliefs (cs : List SectionC.HistoryPlan.Coefficients) (r : Nat → Rat) :
    ∀ (k : Nat) (rs : List SectionC.HistoryPlan.Recipe),
      (SectionC.KeyedInterpreter.operations cs r k rs).map (fun o => o.birth.relief)=
        (List.range' k rs.length).map r := by
  intro k rs
  induction rs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [SectionC.KeyedInterpreter.operations,List.map_cons,ih,List.length_cons,List.range'_succ]
    rfl

/-! ## The constants -/

/-- The unrenamed fixed operations at relief `0`. -/
def baseOps : List Operation :=
  SectionC.KeyedInterpreter.operations SectionC.FixedGuardData.coefficients (fun _ => 0) 0
    SectionC.FixedGuardData.plan

/-- The compiled blocks of the fixed history (constant). -/
def baseBlocks : List (List Instruction) := (sBlocks (S0 0) baseOps).getD []

/-- The facet register quadruples of the fixed reference faces (constant). -/
def fixedRegsOpt : Option (List (R3 × R3 × R3 × R3)) :=
  (sHistoryR (S0 0) baseOps).bind fun B => sReadFaces B SectionC.ReferenceOrderData.referenceArray.toList

theorem emitR_length_eq : ∀ (rs rs' : List Rat) (bs : List (List Instruction)), rs.length=rs'.length →
    (emitR rs bs).length=(emitR rs' bs).length := by
  intro rs
  induction rs with
  | nil => intro rs' bs h; cases rs' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons r rs ih =>
    intro rs' bs h
    cases rs' with
    | nil => simp at h
    | cons r' rs' =>
      cases bs with
      | nil => simp [emitR]
      | cons b bs =>
        simp only [List.length_cons,Nat.add_right_cancel_iff] at h
        have := ih rs' bs h
        simp only [emitR,List.zip_cons_cons,List.flatMap_cons,List.length_append,List.length_cons] at this ⊢
        omega

set_option linter.constructorNameAsVariable false in
theorem hist_structure (n : Nat) (relief : Nat → Rat) (S1 : SState)
    (h : sHistoryR (S0 n) (SectionC.FixedAssociation.fixedOperations n relief)=some S1) :
    S1.prog=SectionC.MacroCircuitData.program++
        emitR ((List.range SectionC.FixedGuardData.plan.length).map relief) baseBlocks ∧
      sReadFaces S1 (SectionD.SourceReferenceSplice.fixedLabels n)=fixedRegsOpt := by
  obtain ⟨ops,hops_def⟩ : ∃ ops, ops=SectionC.KeyedInterpreter.operations
      SectionC.FixedGuardData.coefficients relief 0 SectionC.FixedGuardData.plan := ⟨_,rfl⟩
  have hops : SectionC.FixedAssociation.fixedOperations n relief=ops.map
      (SectionC.FaceRenaming.renameOperation (sourceShift n)) := by
    rw [hops_def]; rfl
  have hsk : ops.map skel=baseOps.map skel := by rw [hops_def]; exact operations_skel _ _ _ _ _
  -- blocks
  obtain ⟨bs,hbs,_,hprog⟩ := sHistoryR_prog _ _ _ h
  have hb1 : sBlocks (S0 n) (SectionC.FixedAssociation.fixedOperations n relief)=sBlocks (S0 0) ops := by
    rw [hops]; exact sBlocks_relab (unshift_shift n) ops _ _ (relab_S0 n)
  have hb2 : sBlocks (S0 0) ops=sBlocks (S0 0) baseOps := sBlocks_same _ _ hsk _ _ ⟨rfl,rfl,rfl⟩
  have hbase : baseBlocks=bs := by
    unfold baseBlocks; rw [← hb2,← hb1,hbs]; rfl
  have hrel : (SectionC.FixedAssociation.fixedOperations n relief).map (fun o => o.birth.relief)=
      (List.range SectionC.FixedGuardData.plan.length).map relief := by
    rw [hops,List.map_map,hops_def]
    have := operations_reliefs SectionC.FixedGuardData.coefficients relief 0 SectionC.FixedGuardData.plan
    rw [List.range_eq_range']
    exact this
  refine ⟨?_,?_⟩
  · rw [hprog,hrel,hbase]; rfl
  -- stores
  have hr1 := sHistoryR_relab (unshift_shift n) ops _ _ (relab_S0 n)
  rw [← hops,h] at hr1
  have hr2 := sHistoryR_same _ _ hsk (S0 0) (S0 0) ⟨rfl,rfl,rfl⟩
  unfold fixedRegsOpt
  revert hr1 hr2
  cases sHistoryR (S0 0) ops with
  | none => intro hr1; exact absurd hr1 (by simp [OptRel])
  | some B =>
    intro hr1 hr2
    cases hB : sHistoryR (S0 0) baseOps with
    | none => rw [hB] at hr2; exact absurd hr2 (by simp [OptRel])
    | some B' =>
      rw [hB] at hr2
      simp only [OptRel] at hr1 hr2
      have e1 := sReadFaces_relab hr1 SectionC.ReferenceOrderData.referenceArray.toList
      have e2 : sReadFaces B SectionC.ReferenceOrderData.referenceArray.toList=
          sReadFaces B' SectionC.ReferenceOrderData.referenceArray.toList := by
        exact sReadFaces_congr hr2.1 hr2.2.1 _
      simp only [Option.bind_some]
      rw [← e2,← e1]
      rfl

end ConvexUnfolding.SectionI.Reg

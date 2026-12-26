module

public import ConvexUnfolding.Nets.Registered.Templates
public import ConvexUnfolding.Polyhedron.Generator.KeyedInterpreter

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Shadow keyed store: the SSA mirror of `KeyedInterpreter.history`

Module `ConvexUnfolding.Nets.Registered.Shadow`.

A shadow state keeps, instead of expression points and normals, **register triples** of an SSA
program, together with the program itself. `sStep` mirrors `KeyedInterpreter.step` exactly:
* it reads the three parent points and the parent normal from the shadow store;
* it compiles the 12 birth templates (`birthPointV`, the three side normals) over those
  12 registers (`compileList`);
* it stores the new point and normals with the same `putPoint`/`putNormal` discipline.

Proved:
* `sStep_rel`: if the shadow state is related to the real state (`SRel`: its program runs to `nodes`,
  all nodes are `Correct`, and every stored point and normal agrees register-wise with the real one),
  the real `step` succeeds, and the 12 birth expressions of that step are annotatable (`StepAnn`),
  then `sStep` succeeds and the new shadow state is related to the new real state.
* `sHistory_rel`: the same for `history` along a list of operations, under `HistAnn`
  (`StepAnn` at every step of the real trajectory).

`StepAnn`/`HistAnn` are the `annotate` side conditions of item 3 (open).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.AnalyticCircuit (annotate)
open ConvexUnfolding.SectionC.HistoryPlan (Labels)
open ConvexUnfolding.SectionC.KeyedInterpreter (State Operation step history putPoint putNormal
  emitNormals SameFace)

/-- Register triples. -/
abbrev R3 := Nat × Nat × Nat

/-- Shadow keyed state: register triples and the SSA program so far. -/
structure SState where
  points : Nat → Option R3
  normals : Labels → Option R3
  prog : List Instruction

def sPut (p : Nat → Option R3) (v : Nat) (val : R3) : Nat → Option R3 :=
  fun q => if q=v then some val else p q

def sPutN (ns : Labels → Option R3) (key : Labels) (val : Option R3) : Labels → Option R3 :=
  fun q => if SameFace q key then val else ns q

def sEmit (ns : Labels → Option R3) (parent : Labels) (v : Nat) (t0 t1 t2 : R3) : Labels → Option R3 :=
  sPutN (sPutN (sPutN (sPutN ns parent none)
    (parent.2.1,parent.2.2,v) (some t0))
    (parent.2.2,parent.1,v) (some t1))
    (parent.1,parent.2.1,v) (some t2)

/-- The 12 slot registers of a parent (default: `p0.x`'s register). -/
def slotsOf (r0 r1 r2 rn : R3) (i : Nat) : Nat :=
  [r0.1,r0.2.1,r0.2.2,r1.1,r1.2.1,r1.2.2,r2.1,r2.2.1,r2.2.2,rn.1,rn.2.1,rn.2.2].getD i r0.1

/-- The 12 birth templates: point, then the three side normals. -/
def birthTemplates (b : Birth) : List VExpr :=
  [(birthPointV b).x,(birthPointV b).y,(birthPointV b).z,
   (side0V b).normal.x,(side0V b).normal.y,(side0V b).normal.z,
   (side1V b).normal.x,(side1V b).normal.y,(side1V b).normal.z,
   (side2V b).normal.x,(side2V b).normal.y,(side2V b).normal.z]

def triple (is : List Nat) (k : Nat) : R3 := (is.getD k 0,is.getD (k+1) 0,is.getD (k+2) 0)

/-- One shadow birth. -/
def sStep (S : SState) (o : Operation) : Option SState := do
  let r0 ← S.points o.address.parent.1
  let r1 ← S.points o.address.parent.2.1
  let r2 ← S.points o.address.parent.2.2
  let rn ← S.normals o.address.parent
  let c := compileList (slotsOf r0 r1 r2 rn) (birthTemplates o.birth) S.prog.length
  return ⟨sPut S.points o.address.vertex (triple c.2 0),
    sEmit S.normals o.address.parent o.address.vertex (triple c.2 3) (triple c.2 6) (triple c.2 9),
    S.prog++c.1⟩

def sHistory : SState → List Operation → Option SState
  | S,[] => some S
  | S,o::os => do sHistory (← sStep S o) os

/-! ## The relation -/

def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | some a,some b => R a b
  | none,none => True
  | _,_ => False

def Idx3 (nodes : List Node) (r : R3) (e : E3) : Prop :=
  IdxN nodes r.1 e.x ∧ IdxN nodes r.2.1 e.y ∧ IdxN nodes r.2.2 e.z

theorem Idx3.extend {nodes : List Node} {r : R3} {e : E3} (h : Idx3 nodes r e) (new : List Node) :
    Idx3 (nodes++new) r e := ⟨idx_extend h.1 new,idx_extend h.2.1 new,idx_extend h.2.2 new⟩

theorem OptRel.mono {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {x : Option α} {y : Option β}, OptRel R x y → OptRel S x y
  | some _,some _,hr => h _ _ hr
  | none,none,_ => trivial
  | some _,none,hr => hr
  | none,some _,hr => hr

/-- Shadow state `S` with program nodes `nodes` mirrors the real state `st`. -/
def SRel (nodes : List Node) (S : SState) (st : State) : Prop :=
  SectionC.CircuitProgram.run [] S.prog=some nodes ∧ (∀ e, e∈nodes → e.Correct) ∧
    (∀ v, OptRel (Idx3 nodes) (S.points v) (st.points v)) ∧
    ∀ q, OptRel (Idx3 nodes) (S.normals q) (st.normals q)

/-- The `annotate` side condition of one real step. -/
def StepAnn (st : State) (o : Operation) : Prop :=
  ∀ p0 p1 p2 n, st.points o.address.parent.1=some p0 → st.points o.address.parent.2.1=some p1 →
    st.points o.address.parent.2.2=some p2 → st.normals o.address.parent=some n →
    ∀ t, t∈birthTemplates o.birth → (annotate (t.subst (facetSlots ⟨p0,p1,p2,n⟩))).isSome

/-- `StepAnn` along the whole real trajectory. -/
def HistAnn : State → List Operation → Prop
  | _,[] => True
  | st,o::os => StepAnn st o ∧ ∀ st', step st o=some st' → HistAnn st' os

/-! ## Helper lemmas -/

theorem allVars_of_forall {P : Nat → Prop} (h : ∀ i, P i) : ∀ t : VExpr, t.AllVars P := by
  intro t
  induction t with
  | var i => exact h i
  | const _ => trivial
  | param => trivial
  | neg a ih => exact ih
  | add a b iha ihb => exact ⟨iha,ihb⟩
  | mul a b iha ihb => exact ⟨iha,ihb⟩
  | inv a ih => exact ih

theorem slots_rep {nodes : List Node} {r0 r1 r2 rn : R3} {p0 p1 p2 n : E3}
    (h0 : Idx3 nodes r0 p0) (h1 : Idx3 nodes r1 p1) (h2 : Idx3 nodes r2 p2) (hn : Idx3 nodes rn n) :
    ∀ i, IdxN nodes (slotsOf r0 r1 r2 rn i) (facetSlots ⟨p0,p1,p2,n⟩ i) := by
  intro i
  match i with
  | 0 => exact h0.1
  | 1 => exact h0.2.1
  | 2 => exact h0.2.2
  | 3 => exact h1.1
  | 4 => exact h1.2.1
  | 5 => exact h1.2.2
  | 6 => exact h2.1
  | 7 => exact h2.2.1
  | 8 => exact h2.2.2
  | 9 => exact hn.1
  | 10 => exact hn.2.1
  | 11 => exact hn.2.2
  | k+12 =>
    have e1 : slotsOf r0 r1 r2 rn (k+12)=r0.1 := by simp [slotsOf]
    have e2 : facetSlots ⟨p0,p1,p2,n⟩ (k+12)=p0.x := by simp [facetSlots]
    rw [e1,e2]; exact h0.1

theorem ListRel.getD_nat {β : Type} {R : Nat → β → Prop} :
    ∀ {as : List Nat} {bs : List β}, ListRel R as bs → ∀ k (hk : k<bs.length), R (as.getD k 0) (bs[k]'hk)
  | _,_,.nil,k,hk => by simp at hk
  | _,_,.cons h t,0,_ => by simpa using h
  | _,_,.cons _ t,k+1,hk => by simpa using ListRel.getD_nat t k (by simpa using hk)

theorem putPoint_rel {nodes : List Node} {sp : Nat → Option R3} {p : Nat → Option E3}
    (h : ∀ v, OptRel (Idx3 nodes) (sp v) (p v)) (w : Nat) (r : R3) (e : E3) (he : Idx3 nodes r e) :
    ∀ v, OptRel (Idx3 nodes) (sPut sp w r v) (putPoint p w e v) := by
  intro v
  simp only [sPut,putPoint]
  split
  · exact he
  · exact h v

theorem putNormal_rel {nodes : List Node} {sn : Labels → Option R3} {n : Labels → Option E3}
    (h : ∀ q, OptRel (Idx3 nodes) (sn q) (n q)) (key : Labels) (r : Option R3) (e : Option E3)
    (he : OptRel (Idx3 nodes) r e) :
    ∀ q, OptRel (Idx3 nodes) (sPutN sn key r q) (putNormal n key e q) := by
  intro q
  simp only [sPutN,putNormal]
  split
  · exact he
  · exact h q

theorem lookup_rel {nodes : List Node} {s : Option R3} {x : Option E3} {e : E3}
    (h : OptRel (Idx3 nodes) s x) (hx : x=some e) : ∃ r, s=some r ∧ Idx3 nodes r e := by
  subst hx
  cases s with
  | none => exact absurd h (by simp [OptRel])
  | some r => exact ⟨r,rfl,h⟩

theorem V3.subst_x (σ : Nat → Expr) (p : V3) : (p.subst σ).x=p.x.subst σ := rfl
theorem V3.subst_y (σ : Nat → Expr) (p : V3) : (p.subst σ).y=p.y.subst σ := rfl
theorem V3.subst_z (σ : Nat → Expr) (p : V3) : (p.subst σ).z=p.z.subst σ := rfl

theorem idx3_of (nodes : List Node) (r : R3) (p : V3) (σ : Nat → Expr)
    (hx : IdxN nodes r.1 (p.x.subst σ)) (hy : IdxN nodes r.2.1 (p.y.subst σ))
    (hz : IdxN nodes r.2.2 (p.z.subst σ)) : Idx3 nodes r (p.subst σ) := by
  unfold Idx3; rw [V3.subst_x,V3.subst_y,V3.subst_z]; exact ⟨hx,hy,hz⟩

/-! ## One step -/

theorem sStep_rel {nodes : List Node} {S : SState} {st st' : State} {o : Operation}
    (hrel : SRel nodes S st) (hstep : step st o=some st') (hann : StepAnn st o) :
    ∃ S' nodes', sStep S o=some S' ∧ SRel nodes' S' st' := by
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
  have hslots := slots_rep i0 i1 i2 i3
  have hlen := run_length _ _ _ hrun
  simp only [List.length_nil,Nat.zero_add] at hlen
  obtain ⟨new,hrun',hcor',hlist⟩ := compileList_correct (slotsOf r0 r1 r2 rn) (facetSlots f)
    (birthTemplates o.birth) nodes hcor (fun t _ => allVars_of_forall hslots t)
    (hann p0 p1 p2 n hp0 hp1 hp2 hn)
  rw [hlen] at hrun' hlist
  -- the twelve result registers
  generalize hc : compileList (slotsOf r0 r1 r2 rn) (birthTemplates o.birth) S.prog.length=c at hrun' hlist
  have g := fun k hk => ListRel.getD_nat hlist k hk
  have hlen12 : (birthTemplates o.birth).length=12 := by simp [birthTemplates]
  have G : ∀ (k : Nat) (hk : k<12) (t : VExpr), (birthTemplates o.birth)[k]'(by omega)=t →
      IdxN (nodes++new) (c.2.getD k 0) (t.subst (facetSlots f)) := by
    intro k hk t ht
    have := g k (by omega)
    rw [ht] at this; exact this
  have hbp := birthPointV_subst f o.birth
  have e0 := side0V_normal f o.birth
  have e1 := side1V_normal f o.birth
  have e2 := side2V_normal f o.birth
  have hP : Idx3 (nodes++new) (triple c.2 0) (SectionC.LiteralStellarBirth.birthPoint f o.birth) := by
    rw [← hbp]
    exact idx3_of _ _ (birthPointV o.birth) _ (G 0 (by decide) (birthPointV o.birth).x (by simp [birthTemplates]))
      (G 1 (by decide) (birthPointV o.birth).y (by simp [birthTemplates])) (G 2 (by decide) (birthPointV o.birth).z (by simp [birthTemplates]))
  have hN0 : Idx3 (nodes++new) (triple c.2 3) ((SectionC.LiteralStellarBirth.side0 f o.birth).normal) := by
    rw [← e0]
    exact idx3_of _ _ (side0V o.birth).normal _ (G 3 (by decide) (side0V o.birth).normal.x (by simp [birthTemplates]))
      (G 4 (by decide) (side0V o.birth).normal.y (by simp [birthTemplates])) (G 5 (by decide) (side0V o.birth).normal.z (by simp [birthTemplates]))
  have hN1 : Idx3 (nodes++new) (triple c.2 6) ((SectionC.LiteralStellarBirth.side1 f o.birth).normal) := by
    rw [← e1]
    exact idx3_of _ _ (side1V o.birth).normal _ (G 6 (by decide) (side1V o.birth).normal.x (by simp [birthTemplates]))
      (G 7 (by decide) (side1V o.birth).normal.y (by simp [birthTemplates])) (G 8 (by decide) (side1V o.birth).normal.z (by simp [birthTemplates]))
  have hN2 : Idx3 (nodes++new) (triple c.2 9) ((SectionC.LiteralStellarBirth.side2 f o.birth).normal) := by
    rw [← e2]
    exact idx3_of _ _ (side2V o.birth).normal _ (G 9 (by decide) (side2V o.birth).normal.x (by simp [birthTemplates]))
      (G 10 (by decide) (side2V o.birth).normal.y (by simp [birthTemplates])) (G 11 (by decide) (side2V o.birth).normal.z (by simp [birthTemplates]))
  refine ⟨⟨sPut S.points o.address.vertex (triple c.2 0),
    sEmit S.normals o.address.parent o.address.vertex (triple c.2 3) (triple c.2 6) (triple c.2 9),
    S.prog++c.1⟩,nodes++new,?_,?_⟩
  · simp [sStep,hr0,hr1,hr2,hrn,hc]
  · subst hst'
    refine ⟨?_,all_correct_append hcor hcor',?_,?_⟩
    · show SectionC.CircuitProgram.run [] (S.prog++c.1)=some (nodes++new)
      rw [run_append,hrun,Option.bind_some]; exact hrun'
    · exact putPoint_rel (fun v => OptRel.mono (fun a b h => Idx3.extend h new) (hpts v)) _ _ _ hP
    · show ∀ q, OptRel (Idx3 (nodes++new)) (sEmit S.normals o.address.parent o.address.vertex
        (triple c.2 3) (triple c.2 6) (triple c.2 9) q) (emitNormals st.normals o.address.parent
        o.address.vertex f o.birth q)
      unfold sEmit emitNormals
      refine putNormal_rel (putNormal_rel (putNormal_rel (putNormal_rel
        (fun q => OptRel.mono (fun a b h => Idx3.extend h new) (hnor q)) _ none none trivial)
        _ (some (triple c.2 3)) (some _) hN0) _ (some (triple c.2 6)) (some _) hN1)
        _ (some (triple c.2 9)) (some _) hN2

/-! ## The whole history -/

theorem sHistory_rel : ∀ (os : List Operation) {nodes : List Node} {S : SState} {st st' : State},
    SRel nodes S st → history st os=some st' → HistAnn st os →
      ∃ S' nodes', sHistory S os=some S' ∧ SRel nodes' S' st' := by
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
    obtain ⟨S1,nodes1,hS1,hrel1⟩ := sStep_rel hrel hs1 hann.1
    obtain ⟨S',nodes',hS',hrel'⟩ := ih hrel1 hh (hann.2 st1 hs1)
    exact ⟨S',nodes',by simp [sHistory,hS1,hS'],hrel'⟩

end ConvexUnfolding.SectionI.Reg

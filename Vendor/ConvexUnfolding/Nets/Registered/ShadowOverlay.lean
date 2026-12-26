module

public import ConvexUnfolding.Nets.Registered.Shadow
public import ConvexUnfolding.Polyhedron.Source.SourceOverlay

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Shadow source overlay and shadow `readFaces`

Module `ConvexUnfolding.Nets.Registered.ShadowOverlay`.

The source rows of `SourceOverlay.overlay` are **closed forms in rational constants**: the source
point `sourcePoint gx gy hx hy` and the normals `normal gx gy` (and `reflectX`) depend on no
register. So the shadow overlay compiles one constant template per row, with no slot, and
stores the result registers with the same `putPoints`/`putNormals` discipline.

Proved:
* template copies `normalV`, `planeDetV`, `intersectionV`, `sourcePointV`, `reflectXV` with
  substitution lemmas valid for **every** substitution (they contain no slot);
* `pointRowsV`/`normalRowsV` mirror `SourceRows.pointRows`/`normalRows` (`pointRowsV_subst`,
  `normalRowsV_subst`);
* `sOverlay_rel`: if `SRel nodes S st`, `nodes ≠ []`, and every row expression is annotatable,
  then the shadow overlay is related to `SourceOverlay.overlay st previous next g gs`;
* `sReadFaces_rel`: `SRel nodes S st` and `readFaces st qs = some fs` give register quadruples
  `FacetIdx`-related to `fs` (`sReadFaces`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.AnalyticCircuit (annotate)
open ConvexUnfolding.SectionC.HistoryPlan (Labels)
open ConvexUnfolding.SectionC.KeyedInterpreter (State putPoint putNormal readFacet readFaces)
open ConvexUnfolding.SectionC.SourceFanGeometry (Gradient)

/-! ## Constant source templates -/

def normalV (gx gy : Rat) : V3 :=
  let q := VExpr.const (gx*gx+gy*gy)
  let f := 1-VExpr.param*q/4
  let z := VExpr.param*q*f*f/4
  ⟨VExpr.const gx*f/(1+z),VExpr.const gy*f/(1+z),(1-z)/(1+z)⟩

theorem normalV_subst (σ : Nat → Expr) (gx gy : Rat) :
    (normalV gx gy).subst σ=SectionC.SourcePlaneLiteral.normal gx gy := rfl

def planeDetV (a b : V3) : VExpr := a.y*b.z-a.z*b.y

def intersectionV (a b : V3) : V3 :=
  let d := planeDetV a b
  let r := -a.x/2
  let t := -b.x/2
  ⟨VExpr.const (1/2)+0*VExpr.param,(r*b.z-a.z*t)/d,(a.y*t-r*b.y)/d⟩

theorem intersectionV_subst (σ : Nat → Expr) (a b : V3) :
    (intersectionV a b).subst σ=SectionC.SourcePlaneLiteral.intersection (a.subst σ) (b.subst σ) := rfl

def sourcePointV (gx gy hx hy : Rat) : V3 := intersectionV (normalV gx gy) (normalV hx hy)

theorem sourcePointV_subst (σ : Nat → Expr) (gx gy hx hy : Rat) :
    (sourcePointV gx gy hx hy).subst σ=SectionC.SourcePlaneLiteral.sourcePoint gx gy hx hy := by
  rw [sourcePointV,intersectionV_subst,normalV_subst,normalV_subst]; rfl

def reflectXV (n : V3) : V3 := ⟨-n.x,n.y,n.z⟩

theorem reflectXV_subst (σ : Nat → Expr) (n : V3) :
    (reflectXV n).subst σ=SectionC.SourceFanGeometry.reflectX (n.subst σ) := rfl

def pointRowsV (next : Nat) (g : Gradient) : List Gradient → List (Nat × V3)
  | [] => []
  | h::hs => (next,sourcePointV g.1 g.2 h.1 h.2)::pointRowsV (next+1) h hs

def normalRowsV (previous next : Nat) (g : Gradient) : List Gradient → List (Labels × V3)
  | [] => [((0,1,previous),normalV g.1 g.2)]
  | h::hs =>
      ((previous,0,next),normalV g.1 g.2)::
      ((1,previous,next),reflectXV (normalV g.1 g.2))::normalRowsV next (next+1) h hs

/-- Template rows and real rows agree under every substitution. -/
def RowsRel {κ : Type} (rows : List (κ × V3)) (rs : List (κ × E3)) : Prop :=
  ListRel (fun r s => r.1=s.1 ∧ ∀ σ, r.2.subst σ=s.2) rows rs

theorem pointRowsV_subst (next : Nat) (g : Gradient) (gs : List Gradient) :
    RowsRel (pointRowsV next g gs) (SectionD.SourceRows.pointRows next g gs) := by
  induction gs generalizing next g with
  | nil => exact ListRel.nil
  | cons h hs ih =>
    exact ListRel.cons ⟨rfl,fun σ => sourcePointV_subst σ _ _ _ _⟩ (ih (next+1) h)

theorem normalRowsV_subst (previous next : Nat) (g : Gradient) (gs : List Gradient) :
    RowsRel (normalRowsV previous next g gs) (SectionD.SourceRows.normalRows previous next g gs) := by
  induction gs generalizing previous next g with
  | nil => exact ListRel.cons ⟨rfl,fun σ => normalV_subst σ _ _⟩ ListRel.nil
  | cons h hs ih =>
    refine ListRel.cons ⟨rfl,fun σ => normalV_subst σ _ _⟩
      (ListRel.cons ⟨rfl,fun σ => ?_⟩ (ih next (next+1) h))
    rw [reflectXV_subst,normalV_subst]

/-! ## Shadow row puts -/

/-- Compile the three coordinates of a constant template at the end of the program. -/
def compile3 (S : SState) (t : V3) : List Instruction × List Nat :=
  compileList (fun _ => 0) [t.x,t.y,t.z] S.prog.length

def sPutPointRow (S : SState) (r : Nat × V3) : SState :=
  ⟨sPut S.points r.1 (triple (compile3 S r.2).2 0),S.normals,S.prog++(compile3 S r.2).1⟩

def sPutNormalRow (S : SState) (r : Labels × V3) : SState :=
  ⟨S.points,sPutN S.normals r.1 (some (triple (compile3 S r.2).2 0)),S.prog++(compile3 S r.2).1⟩

def sPutPointRows (S : SState) (rows : List (Nat × V3)) : SState := rows.foldl sPutPointRow S
def sPutNormalRows (S : SState) (rows : List (Labels × V3)) : SState := rows.foldl sPutNormalRow S

/-- Annotatable coordinates of an expression point. -/
def Ann3 (e : E3) : Prop := (annotate e.x).isSome ∧ (annotate e.y).isSome ∧ (annotate e.z).isSome

/-- Compiling a constant template extends the program and yields a related register triple. -/
theorem compile3_correct {nodes : List Node} {S : SState} (hrun : SectionC.CircuitProgram.run [] S.prog=some nodes)
    (hcor : ∀ e, e∈nodes → e.Correct) (hne : nodes≠[]) (t : V3) (e : E3) (he : ∀ σ, t.subst σ=e)
    (ha : Ann3 e) :
    ∃new, SectionC.CircuitProgram.run [] (S.prog++(compile3 S t).1)=some (nodes++new) ∧
      (∀ x, x∈new → x.Correct) ∧ Idx3 (nodes++new) (triple (compile3 S t).2 0) e := by
  obtain ⟨n0,rest,rfl⟩ : ∃ n0 rest, nodes=n0::rest := by
    cases nodes with
    | nil => exact absurd rfl hne
    | cons n0 rest => exact ⟨n0,rest,rfl⟩
  let σ : Nat → Expr := fun _ => n0.expression
  have hlen := run_length _ _ _ hrun
  simp only [List.length_nil,Nat.zero_add] at hlen
  have hx := he σ
  have hslot : ∀ i, IdxN (n0::rest) ((fun _ => 0) i) (σ i) := fun _ => ⟨n0,rfl,rfl⟩
  obtain ⟨new,hr,hc,hl⟩ := compileList_correct (fun _ => 0) σ [t.x,t.y,t.z] (n0::rest) hcor
    (fun u _ => allVars_of_forall hslot u)
    (by
      intro u hu
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu
      rcases hu with rfl|rfl|rfl
      · rw [show t.x.subst σ=e.x by rw [← hx]; rfl]; exact ha.1
      · rw [show t.y.subst σ=e.y by rw [← hx]; rfl]; exact ha.2.1
      · rw [show t.z.subst σ=e.z by rw [← hx]; rfl]; exact ha.2.2)
  rw [hlen] at hr hl
  refine ⟨new,?_,hc,?_⟩
  · rw [run_append,hrun,Option.bind_some]; exact hr
  · have g := fun k hk => ListRel.getD_nat hl k hk
    refine ⟨?_,?_,?_⟩
    · have := g 0 (by simp); simp only [List.getElem_cons_zero] at this
      rw [show e.x=t.x.subst σ by rw [← hx]; rfl]; exact this
    · have := g 1 (by simp); simp only [List.getElem_cons_succ,List.getElem_cons_zero] at this
      rw [show e.y=t.y.subst σ by rw [← hx]; rfl]; exact this
    · have := g 2 (by simp); simp only [List.getElem_cons_succ,List.getElem_cons_zero] at this
      rw [show e.z=t.z.subst σ by rw [← hx]; rfl]; exact this

theorem putPoints_cons (p : Nat → Option E3) (v : Nat) (x : E3) (rs : List (Nat × E3)) :
    SectionD.SourceRows.putPoints p ((v,x)::rs)=SectionD.SourceRows.putPoints (putPoint p v x) rs := rfl

theorem putNormals_cons (p : Labels → Option E3) (v : Labels) (x : E3) (rs : List (Labels × E3)) :
    SectionD.SourceRows.putNormals p ((v,x)::rs)=SectionD.SourceRows.putNormals (putNormal p v (some x)) rs :=
  rfl

theorem sPutPointRows_rel : ∀ (rows : List (Nat × V3)) (rs : List (Nat × E3)) {nodes : List Node}
    {S : SState} {p : Nat → Option E3} {n : Labels → Option E3},
    RowsRel rows rs → (∀ s, s∈rs → Ann3 s.2) → SRel nodes S ⟨p,n⟩ → nodes≠[] →
      ∃nodes', SRel nodes' (sPutPointRows S rows) ⟨SectionD.SourceRows.putPoints p rs,n⟩ ∧ nodes'≠[] := by
  intro rows
  induction rows with
  | nil =>
    intro rs nodes S p n hr _ hs hne
    cases hr
    exact ⟨nodes,hs,hne⟩
  | cons r rows ih =>
    intro rs nodes S p n hr ha hs hne
    cases hr with
    | cons h1 ht =>
      rename_i s ss
      obtain ⟨hrun,hcor,hpts,hnor⟩ := hs
      obtain ⟨new,hr',hc',hi⟩ := compile3_correct hrun hcor hne r.2 s.2 h1.2 (ha s (by simp))
      have hs1 : SRel (nodes++new) (sPutPointRow S r) ⟨putPoint p s.1 s.2,n⟩ := by
        refine ⟨hr',all_correct_append hcor hc',?_,?_⟩
        · show ∀ v, OptRel (Idx3 (nodes++new)) (sPut S.points r.1 _ v) (putPoint p s.1 s.2 v)
          rw [h1.1]
          exact putPoint_rel (fun v => OptRel.mono (fun a b h => Idx3.extend h new) (hpts v)) _ _ _ hi
        · exact fun q => OptRel.mono (fun a b h => Idx3.extend h new) (hnor q)
      have hne' : nodes++new≠[] := by simp [hne]
      obtain ⟨nodes',h',hne''⟩ := ih ss ht (fun x hx => ha x (by simp [hx])) hs1 hne'
      refine ⟨nodes',?_,hne''⟩
      have e : s=(s.1,s.2) := rfl
      rw [e,putPoints_cons]
      exact h'

theorem sPutNormalRows_rel : ∀ (rows : List (Labels × V3)) (rs : List (Labels × E3)) {nodes : List Node}
    {S : SState} {p : Nat → Option E3} {n : Labels → Option E3},
    RowsRel rows rs → (∀ s, s∈rs → Ann3 s.2) → SRel nodes S ⟨p,n⟩ → nodes≠[] →
      ∃nodes', SRel nodes' (sPutNormalRows S rows) ⟨p,SectionD.SourceRows.putNormals n rs⟩ ∧ nodes'≠[] := by
  intro rows
  induction rows with
  | nil =>
    intro rs nodes S p n hr _ hs hne
    cases hr
    exact ⟨nodes,hs,hne⟩
  | cons r rows ih =>
    intro rs nodes S p n hr ha hs hne
    cases hr with
    | cons h1 ht =>
      rename_i s ss
      obtain ⟨hrun,hcor,hpts,hnor⟩ := hs
      obtain ⟨new,hr',hc',hi⟩ := compile3_correct hrun hcor hne r.2 s.2 h1.2 (ha s (by simp))
      have hs1 : SRel (nodes++new) (sPutNormalRow S r) ⟨p,putNormal n s.1 (some s.2)⟩ := by
        refine ⟨hr',all_correct_append hcor hc',?_,?_⟩
        · exact fun v => OptRel.mono (fun a b h => Idx3.extend h new) (hpts v)
        · show ∀ q, OptRel (Idx3 (nodes++new)) (sPutN S.normals r.1 _ q) (putNormal n s.1 (some s.2) q)
          rw [h1.1]
          exact putNormal_rel (fun q => OptRel.mono (fun a b h => Idx3.extend h new) (hnor q)) _
            (some _) (some _) hi
      have hne' : nodes++new≠[] := by simp [hne]
      obtain ⟨nodes',h',hne''⟩ := ih ss ht (fun x hx => ha x (by simp [hx])) hs1 hne'
      refine ⟨nodes',?_,hne''⟩
      have e : s=(s.1,s.2) := rfl
      rw [e,putNormals_cons]
      exact h'

/-! ## The shadow overlay -/

def sOverlay (S : SState) (previous next : Nat) (g : Gradient) (gs : List Gradient) : SState :=
  sPutNormalRows (sPutPointRows ⟨S.points,sPutN S.normals (0,1,2) none,S.prog⟩ (pointRowsV next g gs))
    (normalRowsV previous next g gs)

/-- **The shadow overlay mirrors `SourceOverlay.overlay`.** -/
theorem sOverlay_rel {nodes : List Node} {S : SState} {st : State} (previous next : Nat) (g : Gradient)
    (gs : List Gradient) (hs : SRel nodes S st) (hne : nodes≠[])
    (hap : ∀ s, s∈SectionD.SourceRows.pointRows next g gs → Ann3 s.2)
    (han : ∀ s, s∈SectionD.SourceRows.normalRows previous next g gs → Ann3 s.2) :
    ∃nodes', SRel nodes' (sOverlay S previous next g gs)
      (SectionD.SourceOverlay.overlay st previous next g gs) ∧ nodes'≠[] := by
  obtain ⟨hrun,hcor,hpts,hnor⟩ := hs
  have h0 : SRel nodes ⟨S.points,sPutN S.normals (0,1,2) none,S.prog⟩ ⟨st.points,putNormal st.normals (0,1,2) none⟩ :=
    ⟨hrun,hcor,hpts,putNormal_rel hnor _ none none trivial⟩
  obtain ⟨n1,h1,hne1⟩ := sPutPointRows_rel _ _ (pointRowsV_subst next g gs) hap h0 hne
  obtain ⟨n2,h2,hne2⟩ := sPutNormalRows_rel _ _ (normalRowsV_subst previous next g gs) han h1 hne1
  exact ⟨n2,h2,hne2⟩

/-! ## Shadow `readFaces` -/

def sReadFacet (S : SState) (f : Labels) : Option (R3 × R3 × R3 × R3) := do
  let p0 ← S.points f.1
  let p1 ← S.points f.2.1
  let p2 ← S.points f.2.2
  let n ← S.normals f
  return (p0,p1,p2,n)

def sReadFaces (S : SState) : List Labels → Option (List (R3 × R3 × R3 × R3))
  | [] => some []
  | f::fs => do return (← sReadFacet S f)::(← sReadFaces S fs)

/-- Register quadruple of a facet. -/
def FacetIdx (nodes : List Node) (r : R3 × R3 × R3 × R3) (f : EFacet) : Prop :=
  Idx3 nodes r.1 f.p0 ∧ Idx3 nodes r.2.1 f.p1 ∧ Idx3 nodes r.2.2.1 f.p2 ∧ Idx3 nodes r.2.2.2 f.normal

theorem sReadFacet_rel {nodes : List Node} {S : SState} {st : State} (hs : SRel nodes S st) (q : Labels)
    (f : EFacet) (hf : readFacet st q=some f) : ∃ r, sReadFacet S q=some r ∧ FacetIdx nodes r f := by
  obtain ⟨_,_,hpts,hnor⟩ := hs
  unfold readFacet at hf
  obtain ⟨p0,hp0,hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨p1,hp1,hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨p2,hp2,hf⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨n,hn,hf⟩ := Option.bind_eq_some_iff.mp hf
  have hf' := (Option.some.inj hf).symm
  subst hf'
  obtain ⟨r0,hr0,i0⟩ := lookup_rel (hpts _) hp0
  obtain ⟨r1,hr1,i1⟩ := lookup_rel (hpts _) hp1
  obtain ⟨r2,hr2,i2⟩ := lookup_rel (hpts _) hp2
  obtain ⟨rn,hrn,i3⟩ := lookup_rel (hnor _) hn
  exact ⟨(r0,r1,r2,rn),by simp [sReadFacet,hr0,hr1,hr2,hrn],i0,i1,i2,i3⟩

/-- **The shadow `readFaces` mirrors `KeyedInterpreter.readFaces`.** -/
theorem sReadFaces_rel {nodes : List Node} {S : SState} {st : State} (hs : SRel nodes S st) :
    ∀ (qs : List Labels) (fs : List EFacet), readFaces st qs=some fs →
      ∃ rs, sReadFaces S qs=some rs ∧ ListRel (FacetIdx nodes) rs fs := by
  intro qs
  induction qs with
  | nil => intro fs h; simp [readFaces] at h; subst h; exact ⟨[],rfl,ListRel.nil⟩
  | cons q qs ih =>
    intro fs h
    unfold readFaces at h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs',hfs,h⟩ := Option.bind_eq_some_iff.mp h
    have e := (Option.some.inj h).symm
    subst e
    obtain ⟨r,hr,hri⟩ := sReadFacet_rel hs q f hf
    obtain ⟨rs,hrs,hrel⟩ := ih fs' hfs
    exact ⟨r::rs,by simp [sReadFaces,hr,hrs],ListRel.cons hri hrel⟩

end ConvexUnfolding.SectionI.Reg

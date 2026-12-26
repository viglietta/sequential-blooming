module

public import ConvexUnfolding.Nets.Registered.CoreInterface
public import ConvexUnfolding.Polyhedron.AnalyticCircuit

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# SSA foundation for the registered `construct` (item 2: `constructW`)

Module `ConvexUnfolding.Nets.Registered.SSA`.

The registered `constructW` must output an SSA program over the inherited
`SectionC.CircuitProgram.Instruction` whose unchanged `run []` reproduces the facet expressions
of `BinarySourceAssembly.construct` **syntactically** (`CircuitsRep`). This module provides the
generic, input-independent part of that compilation:

* `instrWord`, `progWord`: the canonical instruction and program words, with
  `instrWord_rep : InstrRep (instrWord i) i` and `progWord_rep : ProgRep (progWord p) p`;
* `run_append`, `run_extends`, `idx_extend`: running a concatenated program, and the stability of
  register meanings under appending;
* `VExpr`: circuit **templates**, i.e. literal `Expr` syntax with variable slots `var i`, with
  substitution `VExpr.subst σ`;
* `VExpr.compile slots t base`: the SSA instructions of a template whose variables are already
  in registers `slots i`;
* **`compile_correct`**: if the current nodes are `Correct`, every variable slot holds its expression,
  and `annotate (t.subst σ)` succeeds (no zero-jet inverse), then running the compiled
  instructions extends the nodes and the result register holds exactly `t.subst σ`.

How the pieces will be used: the fixed macro circuit `MacroCircuitData.program` is the literal
prefix (CON's `construct_spec` gives `run [] program = some o.environment`). The initial keyed
store is given by register indices (`MacroCircuitData.pointRegisters`, `normalRegisters`). Every
birth of `KeyedInterpreter.history (fixedOperations n relief)` is one template (`birthPoint`,
`side*.normal` as `VExpr` over the 12 parent registers, with the constants `b0 b1 b2 R`), compiled
at the current program length. The relief values enter only as `const` leaves. Not yet done:
the templates for `scalar`/`apex` and their substitution lemmas, the shadow keyed store, the
source overlay, `readFaces`, the registered versions, and `ConstructSpec`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node instruction)
open ConvexUnfolding.SectionC.AnalyticCircuit (annotate)

/-! ## Canonical instruction words -/

/-- The canonical word of one instruction (`InstrRep` format). -/
def instrWord : Instruction → W
  | .constant q => pairWords (natBits 0) (ratWord q)
  | .parameter => pairWords (natBits 1) []
  | .negate a => pairWords (natBits 2) (natBits a)
  | .add a b => pairWords (natBits 3) (pairWords (natBits a) (natBits b))
  | .multiply a b => pairWords (natBits 4) (pairWords (natBits a) (natBits b))
  | .inverse a => pairWords (natBits 5) (natBits a)

theorem instrWord_rep (i : Instruction) : InstrRep (instrWord i) i := by
  cases i with
  | constant q => exact ⟨_,rfl,ratWord_represents q⟩
  | parameter => rfl
  | negate a => exact ⟨_,rfl,natBits_value a⟩
  | add a b => exact ⟨_,_,rfl,natBits_value a,natBits_value b⟩
  | multiply a b => exact ⟨_,_,rfl,natBits_value a,natBits_value b⟩
  | inverse a => exact ⟨_,rfl,natBits_value a⟩

/-- The canonical program word. -/
def progWord (p : List Instruction) : W := encodeList (p.map instrWord)

theorem progWord_rep (p : List Instruction) : ProgRep (progWord p) p := by
  refine ⟨p.map instrWord,rfl,?_⟩
  induction p with
  | nil => exact ListRel.nil
  | cons i p ih => exact ListRel.cons (instrWord_rep i) ih

/-! ## Running concatenated programs -/

theorem run_append (env : List Node) (p q : List Instruction) :
    SectionC.CircuitProgram.run env (p++q)=(SectionC.CircuitProgram.run env p).bind (fun e => SectionC.CircuitProgram.run e q) := by
  induction p generalizing env with
  | nil => rfl
  | cons i p ih =>
    show (do SectionC.CircuitProgram.run (env++[← instruction env i]) (p++q))=
      (do SectionC.CircuitProgram.run (env++[← instruction env i]) p).bind (fun e => SectionC.CircuitProgram.run e q)
    cases instruction env i with
    | none => rfl
    | some n => exact ih (env++[n])

theorem run_extends (env : List Node) (p : List Instruction) (out : List Node)
    (h : SectionC.CircuitProgram.run env p=some out) : ∃new, out=env++new := by
  induction p generalizing env with
  | nil => exact ⟨[],by simpa [SectionC.CircuitProgram.run] using h.symm⟩
  | cons i p ih =>
    unfold SectionC.CircuitProgram.run at h
    obtain ⟨n,_,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨new,hn⟩ := ih _ hr
    exact ⟨n::new,by simp [hn]⟩

/-- Register `i` of `nodes` holds the expression `e`. -/
def IdxN (nodes : List Node) (i : Nat) (e : Expr) : Prop := ∃n, nodes[i]?=some n ∧ n.expression=e

theorem idx_extend {nodes : List Node} {i : Nat} {e : Expr} (h : IdxN nodes i e) (new : List Node) :
    IdxN (nodes++new) i e := by
  obtain ⟨n,hn,he⟩ := h
  have hi : i<nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  exact ⟨n,by rw [List.getElem?_append_left hi]; exact hn,he⟩

theorem idxN_of_idxRep {nodes : List Node} {w : W} {e : Expr} (h : IdxRep nodes w e) :
    IdxN nodes (value w) e := h

/-! ## Templates -/

/-- Literal circuit syntax with variable slots. -/
inductive VExpr where
  | var (i : Nat)
  | const (q : Rat)
  | param
  | neg (a : VExpr)
  | add (a b : VExpr)
  | mul (a b : VExpr)
  | inv (a : VExpr)

/-- Substitution of expressions for the slots. -/
def VExpr.subst (σ : Nat → Expr) : VExpr → Expr
  | .var i => σ i
  | .const q => .const q
  | .param => .param
  | .neg a => .neg (a.subst σ)
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)
  | .inv a => .inv (a.subst σ)

/-- All slots of the template satisfy `P`. -/
def VExpr.AllVars (P : Nat → Prop) : VExpr → Prop
  | .var i => P i
  | .const _ => True
  | .param => True
  | .neg a => a.AllVars P
  | .add a b => a.AllVars P ∧ b.AllVars P
  | .mul a b => a.AllVars P ∧ b.AllVars P
  | .inv a => a.AllVars P

/-- SSA code of a template at program length `base`; result register index. -/
def VExpr.compile (slots : Nat → Nat) : VExpr → Nat → List Instruction × Nat
  | .var i,_ => ([],slots i)
  | .const q,base => ([.constant q],base)
  | .param,base => ([.parameter],base)
  | .neg a,base =>
    let ra := a.compile slots base
    (ra.1++[.negate ra.2],base+ra.1.length)
  | .add a b,base =>
    let ra := a.compile slots base
    let rb := b.compile slots (base+ra.1.length)
    (ra.1++rb.1++[.add ra.2 rb.2],base+ra.1.length+rb.1.length)
  | .mul a b,base =>
    let ra := a.compile slots base
    let rb := b.compile slots (base+ra.1.length)
    (ra.1++rb.1++[.multiply ra.2 rb.2],base+ra.1.length+rb.1.length)
  | .inv a,base =>
    let ra := a.compile slots base
    (ra.1++[.inverse ra.2],base+ra.1.length)

theorem all_correct_append {env new : List Node} (h1 : ∀ e, e∈env → e.Correct)
    (h2 : ∀ e, e∈new → e.Correct) : ∀ e, e∈env++new → e.Correct := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact h1 e h
  · exact h2 e h

theorem run_length (env : List Node) (p : List Instruction) (out : List Node)
    (h : SectionC.CircuitProgram.run env p=some out) : out.length=env.length+p.length := by
  induction p generalizing env with
  | nil => simp [SectionC.CircuitProgram.run] at h; subst h; simp
  | cons i p ih =>
    unfold SectionC.CircuitProgram.run at h
    obtain ⟨n,_,hr⟩ := Option.bind_eq_some_iff.mp h
    have := ih _ hr
    simp at this ⊢; omega

theorem VExpr.AllVars.mono {P Q : Nat → Prop} (hPQ : ∀ i, P i → Q i) (t : VExpr) :
    t.AllVars P → t.AllVars Q := by
  induction t with
  | var i => exact hPQ i
  | const _ => intro _; trivial
  | param => intro _; trivial
  | neg a ih => exact ih
  | add a b iha ihb => exact fun h => ⟨iha h.1,ihb h.2⟩
  | mul a b iha ihb => exact fun h => ⟨iha h.1,ihb h.2⟩
  | inv a ih => exact ih

theorem annotate_neg_isSome {x : Expr} (h : (annotate (.neg x)).isSome) : (annotate x).isSome := by
  cases hx : annotate x <;> simp_all [annotate]

theorem annotate_add_isSome {x y : Expr} (h : (annotate (.add x y)).isSome) :
    (annotate x).isSome ∧ (annotate y).isSome := by
  cases hx : annotate x <;> cases hy : annotate y <;> simp_all [annotate]

theorem annotate_mul_isSome {x y : Expr} (h : (annotate (.mul x y)).isSome) :
    (annotate x).isSome ∧ (annotate y).isSome := by
  cases hx : annotate x <;> cases hy : annotate y <;> simp_all [annotate]

theorem annotate_inv_isSome {x : Expr} (h : (annotate (.inv x)).isSome) :
    ∃ r, annotate x=some r ∧ r.jet.value≠0 := by
  cases hx : annotate x with
  | none => simp [annotate,hx] at h
  | some r =>
    refine ⟨r,rfl,fun hz => ?_⟩
    simp [annotate,hx,hz] at h

/-- Appending one instruction whose evaluation succeeds. -/
theorem run_snoc (env : List Node) (p : List Instruction) (i : Instruction) (mid : List Node) (n : Node)
    (hp : SectionC.CircuitProgram.run env p=some mid) (hi : instruction mid i=some n) : SectionC.CircuitProgram.run env (p++[i])=some (mid++[n]) := by
  rw [run_append,hp]
  simp [SectionC.CircuitProgram.run,hi]

theorem idx_last (nodes : List Node) (n : Node) : (nodes++[n])[nodes.length]?=some n := by simp

/-- **Correctness of template compilation.** -/
theorem compile_correct (slots : Nat → Nat) (σ : Nat → Expr) :
    ∀(t : VExpr) (nodes : List Node), (∀ e, e∈nodes → e.Correct) →
      t.AllVars (fun i => IdxN nodes (slots i) (σ i)) → (annotate (t.subst σ)).isSome →
      ∃new, SectionC.CircuitProgram.run nodes (t.compile slots nodes.length).1=some (nodes++new) ∧
        (∀ e, e∈new → e.Correct) ∧ IdxN (nodes++new) (t.compile slots nodes.length).2 (t.subst σ) := by
  intro t
  induction t with
  | var i =>
    intro nodes _ hv _
    exact ⟨[],by simp [VExpr.compile,SectionC.CircuitProgram.run],by simp,by simpa [VExpr.compile,VExpr.subst,VExpr.AllVars] using hv⟩
  | const q =>
    intro nodes _ _ _
    refine ⟨[⟨.const q,SectionC.AnalyticCircuit.Annotation.constant q⟩],?_,?_,?_⟩
    · simp [VExpr.compile,SectionC.CircuitProgram.run,instruction]
    · intro e he; simp at he; subst he; rfl
    · exact ⟨⟨.const q,SectionC.AnalyticCircuit.Annotation.constant q⟩,by simp [VExpr.compile],rfl⟩
  | param =>
    intro nodes _ _ _
    refine ⟨[⟨.param,SectionC.AnalyticCircuit.Annotation.parameter⟩],?_,?_,?_⟩
    · simp [VExpr.compile,SectionC.CircuitProgram.run,instruction]
    · intro e he; simp at he; subst he; rfl
    · exact ⟨⟨.param,SectionC.AnalyticCircuit.Annotation.parameter⟩,by simp [VExpr.compile],rfl⟩
  | neg a iha =>
    intro nodes hc hv ha
    obtain ⟨new,hr,hnc,⟨na,hna,hea⟩⟩ := iha nodes hc hv (annotate_neg_isSome ha)
    have hca : na.Correct := all_correct_append hc hnc na (List.mem_of_getElem? hna)
    have hlen := run_length _ _ _ hr
    let nn : Node := ⟨.neg na.expression,na.annotation.neg⟩
    refine ⟨new++[nn],?_,?_,?_⟩
    · simp only [VExpr.compile]
      rw [← List.append_assoc]
      exact run_snoc _ _ _ _ nn hr (by simp [instruction,hna,nn])
    · intro e he
      rcases List.mem_append.mp he with h|h
      · exact hnc e h
      · simp at h; subst h
        have hca' : annotate na.expression=some na.annotation := hca
        show annotate (Expr.neg na.expression)=some na.annotation.neg
        simp only [annotate,hca']; rfl
    · refine ⟨nn,?_,by simp [VExpr.subst,hea,nn]⟩
      simp only [VExpr.compile]
      rw [← List.append_assoc]
      have e : nodes.length+(a.compile slots nodes.length).1.length=(nodes++new).length := by
        simp at hlen ⊢; omega
      rw [e]; exact idx_last _ _
  | add a b iha ihb =>
    intro nodes hc hv ha
    obtain ⟨hsa,hsb⟩ := annotate_add_isSome ha
    obtain ⟨new1,hr1,hnc1,ia⟩ := iha nodes hc hv.1 hsa
    have hlen1 := run_length _ _ _ hr1
    have hc1 := all_correct_append hc hnc1
    have hv2 : b.AllVars (fun i => IdxN (nodes++new1) (slots i) (σ i)) :=
      VExpr.AllVars.mono (fun i h => idx_extend h new1) _ hv.2
    obtain ⟨new2,hr2,hnc2,ib⟩ := ihb (nodes++new1) hc1 hv2 hsb
    have eb : (nodes++new1).length=nodes.length+(a.compile slots nodes.length).1.length := by
      simp at hlen1 ⊢; omega
    rw [eb] at hr2 ib
    have hlen2 := run_length _ _ _ hr2
    obtain ⟨na,hna,hea⟩ := idx_extend ia new2
    obtain ⟨nb,hnb,heb⟩ := ib
    have hca : na.Correct := all_correct_append hc1 hnc2 na (List.mem_of_getElem? hna)
    have hcb : nb.Correct := all_correct_append hc1 hnc2 nb (List.mem_of_getElem? hnb)
    have hna2 : (nodes++(new1++new2))[(a.compile slots nodes.length).2]?=some na := by
      simpa [List.append_assoc] using hna
    have hnb2 : (nodes++(new1++new2))[(b.compile slots
        (nodes.length+(a.compile slots nodes.length).1.length)).2]?=some nb := by
      simpa [List.append_assoc] using hnb
    let nn : Node := ⟨.add na.expression nb.expression,na.annotation.add nb.annotation⟩
    refine ⟨new1++new2++[nn],?_,?_,?_⟩
    · simp only [VExpr.compile]
      have h12 : SectionC.CircuitProgram.run nodes ((a.compile slots nodes.length).1++
          (b.compile slots (nodes.length+(a.compile slots nodes.length).1.length)).1)=
          some (nodes++new1++new2) := by
        rw [run_append,hr1]; exact hr2
      rw [show nodes++(new1++new2++[nn])=nodes++new1++new2++[nn] by simp]
      exact run_snoc _ _ _ _ nn h12 (by simp [instruction,hna2,hnb2,nn])
    · intro e he
      simp only [List.mem_append] at he
      rcases he with (h|h)|h
      · exact hnc1 e h
      · exact hnc2 e h
      · simp at h; subst h
        have hca' : annotate na.expression=some na.annotation := hca
        have hcb' : annotate nb.expression=some nb.annotation := hcb
        show annotate (Expr.add na.expression nb.expression)=some (na.annotation.add nb.annotation)
        simp only [annotate,hca',hcb']; rfl
    · refine ⟨nn,?_,by simp [VExpr.subst,hea,heb,nn]⟩
      simp only [VExpr.compile]
      have e : nodes.length+(a.compile slots nodes.length).1.length+
          (b.compile slots (nodes.length+(a.compile slots nodes.length).1.length)).1.length=
          (nodes++new1++new2).length := by
        simp at hlen1 hlen2 ⊢; omega
      rw [e,show nodes++(new1++new2++[nn])=nodes++new1++new2++[nn] by simp]
      exact idx_last _ _
  | mul a b iha ihb =>
    intro nodes hc hv ha
    obtain ⟨hsa,hsb⟩ := annotate_mul_isSome ha
    obtain ⟨new1,hr1,hnc1,ia⟩ := iha nodes hc hv.1 hsa
    have hlen1 := run_length _ _ _ hr1
    have hc1 := all_correct_append hc hnc1
    have hv2 : b.AllVars (fun i => IdxN (nodes++new1) (slots i) (σ i)) :=
      VExpr.AllVars.mono (fun i h => idx_extend h new1) _ hv.2
    obtain ⟨new2,hr2,hnc2,ib⟩ := ihb (nodes++new1) hc1 hv2 hsb
    have eb : (nodes++new1).length=nodes.length+(a.compile slots nodes.length).1.length := by
      simp at hlen1 ⊢; omega
    rw [eb] at hr2 ib
    have hlen2 := run_length _ _ _ hr2
    obtain ⟨na,hna,hea⟩ := idx_extend ia new2
    obtain ⟨nb,hnb,heb⟩ := ib
    have hca : na.Correct := all_correct_append hc1 hnc2 na (List.mem_of_getElem? hna)
    have hcb : nb.Correct := all_correct_append hc1 hnc2 nb (List.mem_of_getElem? hnb)
    have hna2 : (nodes++(new1++new2))[(a.compile slots nodes.length).2]?=some na := by
      simpa [List.append_assoc] using hna
    have hnb2 : (nodes++(new1++new2))[(b.compile slots
        (nodes.length+(a.compile slots nodes.length).1.length)).2]?=some nb := by
      simpa [List.append_assoc] using hnb
    let nn : Node := ⟨.mul na.expression nb.expression,na.annotation.mul nb.annotation⟩
    refine ⟨new1++new2++[nn],?_,?_,?_⟩
    · simp only [VExpr.compile]
      have h12 : SectionC.CircuitProgram.run nodes ((a.compile slots nodes.length).1++
          (b.compile slots (nodes.length+(a.compile slots nodes.length).1.length)).1)=
          some (nodes++new1++new2) := by
        rw [run_append,hr1]; exact hr2
      rw [show nodes++(new1++new2++[nn])=nodes++new1++new2++[nn] by simp]
      exact run_snoc _ _ _ _ nn h12 (by simp [instruction,hna2,hnb2,nn])
    · intro e he
      simp only [List.mem_append] at he
      rcases he with (h|h)|h
      · exact hnc1 e h
      · exact hnc2 e h
      · simp at h; subst h
        have hca' : annotate na.expression=some na.annotation := hca
        have hcb' : annotate nb.expression=some nb.annotation := hcb
        show annotate (Expr.mul na.expression nb.expression)=some (na.annotation.mul nb.annotation)
        simp only [annotate,hca',hcb']; rfl
    · refine ⟨nn,?_,by simp [VExpr.subst,hea,heb,nn]⟩
      simp only [VExpr.compile]
      have e : nodes.length+(a.compile slots nodes.length).1.length+
          (b.compile slots (nodes.length+(a.compile slots nodes.length).1.length)).1.length=
          (nodes++new1++new2).length := by
        simp at hlen1 hlen2 ⊢; omega
      rw [e,show nodes++(new1++new2++[nn])=nodes++new1++new2++[nn] by simp]
      exact idx_last _ _
  | inv a iha =>
    intro nodes hc hv ha
    obtain ⟨r,hrann,hrz⟩ := annotate_inv_isSome ha
    obtain ⟨new,hr,hnc,⟨na,hna,hea⟩⟩ := iha nodes hc hv (by simp [hrann])
    have hca : na.Correct := all_correct_append hc hnc na (List.mem_of_getElem? hna)
    have hann : na.annotation=r := by
      have h1 : annotate na.expression=some na.annotation := hca
      rw [hea,hrann] at h1
      exact (Option.some.inj h1).symm
    have hlen := run_length _ _ _ hr
    let nn : Node := ⟨.inv na.expression,na.annotation.inv⟩
    refine ⟨new++[nn],?_,?_,?_⟩
    · simp only [VExpr.compile]
      rw [← List.append_assoc]
      exact run_snoc _ _ _ _ nn hr (by simp [instruction,hna,nn,hann,hrz])
    · intro e he
      rcases List.mem_append.mp he with h|h
      · exact hnc e h
      · simp at h; subst h
        have hca' : annotate na.expression=some na.annotation := hca
        show annotate (Expr.inv na.expression)=some na.annotation.inv
        simp only [annotate,hca',hann]
        simp [hrz]
    · refine ⟨nn,?_,by simp [VExpr.subst,hea,nn]⟩
      simp only [VExpr.compile]
      rw [← List.append_assoc]
      have e : nodes.length+(a.compile slots nodes.length).1.length=(nodes++new).length := by
        simp at hlen ⊢; omega
      rw [e]; exact idx_last _ _

/-! ## Compiling a list of templates -/

theorem ListRel.mono {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {as : List α} {bs : List β}, ListRel R as bs → ListRel S as bs
  | _,_,.nil => .nil
  | _,_,.cons h t => .cons (hRS _ _ h) (ListRel.mono hRS t)

/-- SSA code of a list of templates, compiled one after the other; result registers. -/
def compileList (slots : Nat → Nat) : List VExpr → Nat → List Instruction × List Nat
  | [],_ => ([],[])
  | t::ts,base =>
    let r := t.compile slots base
    let rs := compileList slots ts (base+r.1.length)
    (r.1++rs.1,r.2::rs.2)

/-- **Correctness of compiling a list of templates.** -/
theorem compileList_correct (slots : Nat → Nat) (σ : Nat → Expr) :
    ∀(ts : List VExpr) (nodes : List Node), (∀ e, e∈nodes → e.Correct) →
      (∀ t, t∈ts → t.AllVars (fun i => IdxN nodes (slots i) (σ i))) →
      (∀ t, t∈ts → (annotate (t.subst σ)).isSome) →
      ∃new, SectionC.CircuitProgram.run nodes (compileList slots ts nodes.length).1=some (nodes++new) ∧
        (∀ e, e∈new → e.Correct) ∧
        ListRel (fun i t => IdxN (nodes++new) i (t.subst σ)) (compileList slots ts nodes.length).2 ts := by
  intro ts
  induction ts with
  | nil => intro nodes _ _ _; exact ⟨[],by simp [compileList,SectionC.CircuitProgram.run],by simp,by
      simpa [compileList] using (ListRel.nil : ListRel (fun i t => IdxN nodes i (VExpr.subst σ t)) [] [])⟩
  | cons t ts ih =>
    intro nodes hc hv ha
    obtain ⟨new1,hr1,hnc1,i1⟩ := compile_correct slots σ t nodes hc (hv t (by simp)) (ha t (by simp))
    have hlen1 := run_length _ _ _ hr1
    have hc1 := all_correct_append hc hnc1
    have hv2 : ∀ u, u∈ts → u.AllVars (fun i => IdxN (nodes++new1) (slots i) (σ i)) :=
      fun u hu => VExpr.AllVars.mono (fun i h => idx_extend h new1) _ (hv u (by simp [hu]))
    obtain ⟨new2,hr2,hnc2,hrel⟩ := ih (nodes++new1) hc1 hv2 (fun u hu => ha u (by simp [hu]))
    have eb : (nodes++new1).length=nodes.length+(t.compile slots nodes.length).1.length := by
      simp at hlen1 ⊢; omega
    rw [eb] at hr2 hrel
    refine ⟨new1++new2,?_,?_,?_⟩
    · simp only [compileList]
      rw [run_append,hr1]
      simpa [List.append_assoc] using hr2
    · intro e he
      rcases List.mem_append.mp he with h|h
      · exact hnc1 e h
      · exact hnc2 e h
    · simp only [compileList]
      refine ListRel.cons ?_ ?_
      · simpa [List.append_assoc] using idx_extend i1 new2
      · exact ListRel.mono (fun i u h => by simpa [List.append_assoc] using h) hrel

end ConvexUnfolding.SectionI.Reg

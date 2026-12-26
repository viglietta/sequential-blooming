module

public import ConvexUnfolding.Nets.FixedSupport.FixedSupportAssembly
public import ConvexUnfolding.Polyhedron.Generator.FixedGuardVertices

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Corner identity by label: equal inherited labels give equal points

In the actual inherited fixed geometry two facet corners that carry the same
inherited vertex label are the same point, for EVERY relief function (not only
the Theorem A box).

* `Consistent fs ls`: in the facet list `fs` with label triples `ls`, any two
  corners with the same label are equal.
* `step_consistent`, `replay_consistent`: one stellar birth (resp. a whole
  schedule) preserves consistency when the new vertex label is fresh; this is
  generic in the height carrier `Z` and the apex rule `ap`.
* `macro_consistent`: the 24 macro facets are consistent (from the kernel
  certificate `macro_ok`: each macro corner is pinned by the table record of its
  label).
* `actual_consistent` and `corner_label_point`: the actual output of
  `CyclicHistory.history` over the actual macro execution with the actual
  887-birth schedule; freshness is the inherited `fixed_vertex_labels_fresh`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.FixedSupportCompletion
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.CircuitProgram

section Generic
variable {Z : Type}

/-- `p` is the corner of `f` whose label (in the triple `t`) is `j`. -/
def CornerAt (f : RFacet Z) (t : Labels) (j : Nat) (p : RPt Z) : Prop :=
  (t.1=j ∧ f.p0=p) ∨ (t.2.1=j ∧ f.p1=p) ∨ (t.2.2=j ∧ f.p2=p)

/-- Equal labels carry equal corners throughout a labelled facet list. -/
def Consistent (fs : List (RFacet Z)) (ls : List Labels) : Prop :=
  ∀ f t f' t' j p q, (f,t)∈fs.zip ls → (f',t')∈fs.zip ls →
    CornerAt f t j p → CornerAt f' t' j q → p=q

/-- Every label of every triple lies in `seen`. -/
def LabelsIn (ls : List Labels) (seen : List Nat) : Prop :=
  ∀ t, t∈ls → t.1∈seen ∧ t.2.1∈seen ∧ t.2.2∈seen

theorem mem_zip_take {α β : Type} : ∀ (l : List α) (l' : List β) (n : Nat) (x : α×β),
    x∈(l.take n).zip (l'.take n) → x∈l.zip l'
  | [],_,_,_,h => by simp at h
  | _::_,[],_,_,h => by simp at h
  | _::_,_::_,0,_,h => by simp at h
  | a::l,b::l',n+1,x,h => by
    simp only [List.take_succ_cons,List.zip_cons_cons,List.mem_cons] at h ⊢
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (mem_zip_take l l' n x h)

theorem mem_zip_drop {α β : Type} : ∀ (l : List α) (l' : List β) (n : Nat) (x : α×β),
    x∈(l.drop n).zip (l'.drop n) → x∈l.zip l'
  | [],_,_,_,h => by simp at h
  | _::_,[],_,_,h => by simp at h
  | _::_,_::_,0,_,h => by simpa using h
  | a::l,b::l',n+1,x,h => by
    simp only [List.drop_succ_cons] at h
    simp only [List.zip_cons_cons,List.mem_cons]
    exact Or.inr (mem_zip_drop l l' n x h)

theorem cornerAt_label (f : RFacet Z) (t : Labels) (j : Nat) (p : RPt Z) (h : CornerAt f t j p) :
    j=t.1 ∨ j=t.2.1 ∨ j=t.2.2 := by
  rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

theorem cornerAt_rotate (r : Turn) (f : RFacet Z) (t : Labels) (j : Nat) (p : RPt Z)
    (h : CornerAt (rrotate r f) (rotateLabels r t) j p) : CornerAt f t j p := by
  cases r
  · exact h
  · simp only [CornerAt,rrotate,RFacet.cycle,rotateLabels] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · simp only [CornerAt,rrotate,RFacet.cycle,rotateLabels] at h
    rcases h with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem rotate_labelsIn (r : Turn) (t : Labels) (seen : List Nat)
    (h : t.1∈seen ∧ t.2.1∈seen ∧ t.2.2∈seen) :
    (rotateLabels r t).1∈seen ∧ (rotateLabels r t).2.1∈seen ∧ (rotateLabels r t).2.2∈seen := by
  obtain ⟨h1,h2,h3⟩ := h
  cases r
  · exact ⟨h1,h2,h3⟩
  · exact ⟨h2,h3,h1⟩
  · exact ⟨h3,h1,h2⟩

/-- Corners of the three children: an old corner of the split facet, or the apex. -/
theorem split_corner (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (f : RFacet Z) (it : RItem Z)
    (t : Labels) (v : Nat) (g : RFacet Z) (u : Labels) (j : Nat) (p : RPt Z)
    (hm : (g,u)∈(rsplit ap f it).zip (children t v)) (hc : CornerAt g u j p) :
    CornerAt f t j p ∨ (j=v ∧ p=rapex ap f it) := by
  simp only [rsplit,children,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,
    Prod.mk.injEq,List.not_mem_nil,or_false] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases hc with h|h|⟨h1,h2⟩
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨h1.symm,h2.symm⟩
  · rcases hc with h|h|⟨h1,h2⟩
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨h1.symm,h2.symm⟩
  · rcases hc with h|h|⟨h1,h2⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr ⟨h1.symm,h2.symm⟩

theorem split_labels (t : Labels) (v : Nat) (seen : List Nat)
    (h : t.1∈seen ∧ t.2.1∈seen ∧ t.2.2∈seen) :
    ∀ u, u∈children t v → u.1∈seen++[v] ∧ u.2.1∈seen++[v] ∧ u.2.2∈seen++[v] := by
  obtain ⟨h1,h2,h3⟩ := h
  intro u hu
  simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl <;> simp_all

/-- One birth with a fresh vertex label preserves consistency. -/
theorem step_consistent (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z)
    (fs : List (RFacet Z)) (ls : List Labels) (seen : List Nat) (idx : Nat) (r : Turn)
    (it : RItem Z) (f : RFacet Z) (t parent : Labels) (v : Nat)
    (hlen : fs.length=ls.length) (hc : Consistent fs ls) (hin : LabelsIn ls seen)
    (hv : v∉seen) (hf : fs[idx]?=some f) (ht : ls[idx]?=some t) (hp : rotateLabels r t=parent) :
    (fs.take idx++rsplit ap (rrotate r f) it++fs.drop (idx+1)).length=
        (ls.take idx++children parent v++ls.drop (idx+1)).length ∧
      Consistent (fs.take idx++rsplit ap (rrotate r f) it++fs.drop (idx+1))
        (ls.take idx++children parent v++ls.drop (idx+1)) ∧
      LabelsIn (ls.take idx++children parent v++ls.drop (idx+1)) (seen++[v]) := by
  have hft : (f,t)∈fs.zip ls := List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hf,ht⟩)
  have htl : t∈ls := List.mem_of_getElem? ht
  have hl1 : (fs.take idx).length=(ls.take idx).length := by
    simp only [List.length_take,hlen]
  have hl2 : (fs.take idx++rsplit ap (rrotate r f) it).length=
      (ls.take idx++children parent v).length := by
    simp only [List.length_append,hl1,rsplit,children,List.length_cons,List.length_nil]
  have hzip : (fs.take idx++rsplit ap (rrotate r f) it++fs.drop (idx+1)).zip
      (ls.take idx++children parent v++ls.drop (idx+1))=
      ((fs.take idx).zip (ls.take idx)++(rsplit ap (rrotate r f) it).zip (children parent v))++
        (fs.drop (idx+1)).zip (ls.drop (idx+1)) := by
    rw [List.zip_append hl2,List.zip_append hl1]
  -- classification of corners of the new list
  have hclass : ∀ g u j p, (g,u)∈(fs.take idx++rsplit ap (rrotate r f) it++fs.drop (idx+1)).zip
      (ls.take idx++children parent v++ls.drop (idx+1)) → CornerAt g u j p →
      (∃ g' u', (g',u')∈fs.zip ls ∧ CornerAt g' u' j p) ∨
        (j=v ∧ p=rapex ap (rrotate r f) it) := by
    intro g u j p hm hcor
    rw [hzip] at hm
    simp only [List.mem_append] at hm
    rcases hm with (hm|hm)|hm
    · exact Or.inl ⟨g,u,mem_zip_take fs ls idx _ hm,hcor⟩
    · rcases split_corner ap (rrotate r f) it parent v g u j p hm hcor with h|h
      · rw [← hp] at h
        exact Or.inl ⟨f,t,hft,cornerAt_rotate r f t j p h⟩
      · exact Or.inr h
    · exact Or.inl ⟨g,u,mem_zip_drop fs ls (idx+1) _ hm,hcor⟩
  have hold : ∀ g u j p, (g,u)∈fs.zip ls → CornerAt g u j p → j∈seen := by
    intro g u j p hm hcor
    have hu := hin u (List.of_mem_zip hm).2
    rcases cornerAt_label g u j p hcor with rfl|rfl|rfl
    · exact hu.1
    · exact hu.2.1
    · exact hu.2.2
  refine ⟨by simp only [List.length_append,List.length_take,List.length_drop,rsplit,children,
    List.length_cons,List.length_nil,hlen],?_,?_⟩
  · intro g u g' u' j p q hm hm' hc1 hc2
    rcases hclass g u j p hm hc1 with ⟨a,b,hab,hca⟩|⟨hj,hpa⟩ <;>
      rcases hclass g' u' j q hm' hc2 with ⟨a',b',hab',hca'⟩|⟨hj',hqa⟩
    · exact hc a b a' b' j p q hab hab' hca hca'
    · exact absurd (hj' ▸ hold a b j p hab hca) hv
    · exact absurd (hj ▸ hold a' b' j q hab' hca') hv
    · rw [hpa,hqa]
  · intro u hu
    simp only [List.mem_append] at hu
    have hsub : ∀ n, n∈seen → n∈seen++[v] := fun n hn => List.mem_append_left _ hn
    rcases hu with (hu|hu)|hu
    · have h := hin u (List.mem_of_mem_take hu)
      exact ⟨hsub _ h.1,hsub _ h.2.1,hsub _ h.2.2⟩
    · rw [← hp] at hu
      exact split_labels _ v seen (rotate_labelsIn r t seen (hin t htl)) u hu
    · have h := hin u (List.mem_of_mem_drop hu)
      exact ⟨hsub _ h.1,hsub _ h.2.1,hsub _ h.2.2⟩

/-- A whole schedule with pairwise fresh vertex labels preserves consistency. -/
theorem replay_consistent (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (rr : Nat → Z) :
    ∀ (rs : List Recipe) (k : Nat) (fs : List (RFacet Z)) (ls lsOut : List Labels)
      (seen : List Nat) (out : List (RFacet Z)),
      fs.length=ls.length → Consistent fs ls → LabelsIn ls seen →
      (seen++rs.map (fun r => r.address.vertex)).Nodup →
      labelRun ls (rs.map Recipe.address)=some lsOut →
      rhist ap fs (planItemsFrom rr k rs)=some out → out.length=lsOut.length ∧ Consistent out lsOut := by
  intro rs
  induction rs with
  | nil =>
    intro k fs ls lsOut seen out hlen hc _ _ hl hr
    cases Option.some.inj hl
    cases Option.some.inj hr
    exact ⟨hlen,hc⟩
  | cons rc rcs ih =>
    intro k fs ls lsOut seen out hlen hc hin hnd hl hr
    simp only [List.map_cons,labelRun] at hl
    obtain ⟨ls1,hstep,hrest⟩ := Option.bind_eq_some_iff.mp hl
    unfold labelStep at hstep
    obtain ⟨t,ht,hstep⟩ := Option.bind_eq_some_iff.mp hstep
    split at hstep
    next hrot =>
      cases Option.some.inj hstep
      simp only [planItemsFrom] at hr
      rw [rhist_cons] at hr
      obtain ⟨mid,hmid,hrest'⟩ := Option.bind_eq_some_iff.mp hr
      rw [rstep_eq] at hmid
      obtain ⟨f,hf,hmid⟩ := Option.map_eq_some_iff.mp hmid
      subst hmid
      simp only [List.map_cons] at hnd
      have hv : rc.address.vertex∉seen := by
        intro hmem
        exact (List.nodup_append.mp hnd).2.2 _ hmem _ (List.mem_cons_self) rfl
      have hnd' : (seen++[rc.address.vertex]++rcs.map (fun r => r.address.vertex)).Nodup := by
        simpa only [List.append_assoc,List.singleton_append] using hnd
      obtain ⟨hlen',hc',hin'⟩ := step_consistent ap fs ls seen rc.address.facetIndex rc.address.turn
        _ f t rc.address.parent rc.address.vertex hlen hc hin hv hf ht hrot
      exact ih (k+1) _ _ lsOut _ out hlen' hc' hin' hnd' hrest hrest'
    next => simp at hstep

theorem rel2_length {α β : Type} (P : α → β → Prop) :
    ∀ (as : List α) (bs : List β), Rel2 P as bs → as.length=bs.length
  | [],[],_ => rfl
  | _::as,_::bs,h => by simp only [List.length_cons,rel2_length P as bs h.2]
  | [],_::_,h => by simp [Rel2] at h
  | _::_,[],h => by simp [Rel2] at h

theorem rel2_mem_zip {α β : Type} (P : α → β → Prop) :
    ∀ (as : List α) (bs : List β) (a : α) (b : β), Rel2 P as bs → (a,b)∈as.zip bs → P a b
  | [],[],_,_,_,hm => by simp at hm
  | x::as,y::bs,a,b,h,hm => by
    simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩|hm
    · exact h.1
    · exact rel2_mem_zip P as bs a b h.2 hm
  | [],_::_,_,_,h,_ => by simp [Rel2] at h
  | _::_,[],_,_,h,_ => by simp [Rel2] at h

end Generic

/-! ### The actual fixed geometry -/

theorem macro_rel : Rel2 (FacetRel glob vtab) macroForm macroLabels :=
  listMatch_sound glob vtab macroForm macroLabels macro_ok

/-- A macro corner is pinned by the table record of its label. -/
theorem macro_corner_record (f : RFacet Rat) (t : Labels) (hm : (f,t)∈macroRef.zip macroLabels)
    (j : Nat) (p : RPt Rat) (hc : CornerAt f t j p) :
    ∃ v, vtab[j]?=some v ∧ CornerRel glob (p.map constForm) v := by
  have hm' : (f.map constForm,t)∈macroForm.zip macroLabels := by
    unfold macroForm
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨(f,t),hm,rfl⟩
  obtain ⟨va,vb,vc,ha,hb,hc',ra,rb,rc⟩ := rel2_mem_zip _ _ _ _ _ macro_rel hm'
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨va,ha,ra⟩
  · exact ⟨vb,hb,rb⟩
  · exact ⟨vc,hc',rc⟩

theorem macro_consistent : macroRef.length=macroLabels.length ∧ Consistent macroRef macroLabels := by
  refine ⟨?_,?_⟩
  · have h := rel2_length _ _ _ macro_rel
    unfold macroForm at h
    rw [List.length_map] at h
    exact h
  · intro f t f' t' j p q hm hm' hc hc'
    obtain ⟨v,hv,r⟩ := macro_corner_record f t hm j p hc
    obtain ⟨v',hv',r'⟩ := macro_corner_record f' t' hm' j q hc'
    rw [hv] at hv'
    cases Option.some.inj hv'
    obtain ⟨x1,y1,z1,_⟩ := r
    obtain ⟨x2,y2,z2,_⟩ := r'
    have hdx : (glob.dx:Rat)≠0 := Rat.ne_of_gt (by exact_mod_cast glob_dx)
    have hdh : (glob.dh:Rat)≠0 := Rat.ne_of_gt (by exact_mod_cast glob_dh)
    simp only [RPt.map,constForm] at x1 y1 z1 x2 y2 z2
    have ex : p.x=q.x := by
      have h0 : (p.x-q.x)*(glob.dx:Rat)=0 := by grind
      rcases Rat.mul_eq_zero.mp h0 with h|h
      · grind
      · exact absurd h hdx
    have ey : p.y=q.y := by
      have h0 : (p.y-q.y)*(glob.dx:Rat)=0 := by grind
      rcases Rat.mul_eq_zero.mp h0 with h|h
      · grind
      · exact absurd h hdx
    have ez : p.z=q.z := by
      have h0 : (p.z-q.z)*(glob.dh:Rat)=0 := by grind
      rcases Rat.mul_eq_zero.mp h0 with h|h
      · grind
      · exact absurd h hdh
    cases p; cases q
    simp only at ex ey ez
    rw [ex,ey,ez]

theorem macro_labelsIn : LabelsIn macroLabels macroVertices := by
  unfold LabelsIn
  decide

/-- The actual output is label-consistent and has one facet per final label
triple (1798), for every relief function. -/
theorem actual_consistent_length (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (relief : Nat → Rat) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions relief)=some out) :
    (out.map refFacet).length=labels14.length ∧ Consistent (out.map refFacet) labels14 := by
  obtain ⟨hlen,hc⟩ := macro_consistent
  have hnd : (macroVertices++plan.map (fun r => r.address.vertex)).Nodup :=
    fixed_vertex_labels_fresh
  exact replay_consistent ratAp relief plan 0 macroRef macroLabels labels14 macroVertices
    (out.map refFacet) hlen hc macro_labelsIn hnd plan_label_replay
    (fixed_reference env hrun relief out hh)

theorem actual_consistent (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (relief : Nat → Rat) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions relief)=some out) :
    Consistent (out.map refFacet) labels14 :=
  (actual_consistent_length env hrun relief out hh).2

theorem actual_length (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (relief : Nat → Rat) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions relief)=some out) :
    out.length=1798 := by
  have h := (actual_consistent_length env hrun relief out hh).1
  rw [List.length_map,final_face_count] at h
  exact h

/-- `p` is the corner of the actual facet `f` (labels `t`) whose label is `j`. -/
def ECornerAt (f : EFacet) (t : Labels) (j : Nat) (p : ConvexUnfolding.RationalArea.Q3) : Prop :=
  (t.1=j ∧ (f.value 0).p0=p) ∨ (t.2.1=j ∧ (f.value 0).p1=p) ∨ (t.2.2=j ∧ (f.value 0).p2=p)

theorem ecorner_ref (f : EFacet) (t : Labels) (j : Nat) (p : ConvexUnfolding.RationalArea.Q3) (h : ECornerAt f t j p) :
    ∃ P, CornerAt (refFacet f) t j P ∧ p=⟨P.x,P.y,P.z⟩ := by
  have hv := value_corners f
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨_,Or.inl ⟨h1,rfl⟩,by rw [← h2,hv.1]⟩
  · exact ⟨_,Or.inr (Or.inl ⟨h1,rfl⟩),by rw [← h2,hv.2.1]⟩
  · exact ⟨_,Or.inr (Or.inr ⟨h1,rfl⟩),by rw [← h2,hv.2.2]⟩

/-- **Corner identity by label.** Two corners of actual fixed facets carrying the
same inherited label are the same point (at the reference parameter), for every
relief function. -/
theorem corner_label_point (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (relief : Nat → Rat) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions relief)=some out)
    (i k : Nat) (f g : EFacet) (hf : out[i]?=some f) (hg : out[k]?=some g)
    (t u : Labels) (ht : labels14[i]?=some t) (hu : labels14[k]?=some u)
    (j : Nat) (p q : ConvexUnfolding.RationalArea.Q3) (hp : ECornerAt f t j p) (hq : ECornerAt g u j q) : p=q := by
  have hc := actual_consistent env hrun relief out hh
  have hmf : (refFacet f,t)∈(out.map refFacet).zip labels14 :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨by rw [List.getElem?_map,hf]; rfl,ht⟩)
  have hmg : (refFacet g,u)∈(out.map refFacet).zip labels14 :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨by rw [List.getElem?_map,hg]; rfl,hu⟩)
  obtain ⟨P,hP,rfl⟩ := ecorner_ref f t j p hp
  obtain ⟨Q,hQ,rfl⟩ := ecorner_ref g u j q hq
  rw [hc _ _ _ _ j P Q hmf hmg hP hQ]

end ConvexUnfolding.SectionI.FixedSupportCompletion

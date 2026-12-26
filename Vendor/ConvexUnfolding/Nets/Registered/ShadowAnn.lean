module

public import ConvexUnfolding.Nets.Registered.ShadowConstruct
public import ConvexUnfolding.Polyhedron.LiteralStellarBirth

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Reducing the `annotate` side conditions to inherited safety

Module `ConvexUnfolding.Nets.Registered.ShadowAnn`.

Proved:
* `annotate_of_safe : ExprSafety.Safe e → (annotate e).isSome` (every inverse has a nonzero jet);
* `stepAnn_of_good`: `StepAnn st o` holds whenever the parent facet read from the store is
  `EFacet.Good` and the birth is `Birth.Valid`. This uses the inherited `birthPoint_safe` and
  `sides_safe`.
* `histAnn_of_good`: `HistAnn` along the keyed history from `KeyedGood` (every parent facet read
  along the actual trajectory is `Good`, every birth `Valid`).

Open: `KeyedGood` for the actual fixed history. Also open: `Ann3` for the
source rows (`SourcePlaneLiteral.normal`, `sourcePoint`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3 Safe safe_jet)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)
open ConvexUnfolding.SectionC.AnalyticCircuit (annotate annotate_sound)
open ConvexUnfolding.SectionC.KeyedInterpreter (State Operation step)

theorem annotate_of_safe : ∀ (e : Expr), Safe e → ∃ a, annotate e=some a := by
  intro e
  induction e with
  | const q => intro _; exact ⟨_,rfl⟩
  | param => intro _; exact ⟨_,rfl⟩
  | neg a ih => intro h; obtain ⟨r,hr⟩ := ih h; exact ⟨r.neg,by simp [annotate,hr]⟩
  | add a b iha ihb =>
    intro h; obtain ⟨r,hr⟩ := iha h.1; obtain ⟨s,hs⟩ := ihb h.2; exact ⟨r.add s,by simp [annotate,hr,hs]⟩
  | mul a b iha ihb =>
    intro h; obtain ⟨r,hr⟩ := iha h.1; obtain ⟨s,hs⟩ := ihb h.2; exact ⟨r.mul s,by simp [annotate,hr,hs]⟩
  | inv a ih =>
    intro h
    obtain ⟨r,hr⟩ := ih h.1
    have hj : r.jet=SectionC.ExprSafety.totalJet a := by
      have h1 := (annotate_sound a r hr).1
      rw [safe_jet a h.1] at h1
      exact (Option.some.inj h1).symm
    have hz : r.jet.value≠0 := by rw [hj]; exact h.2
    exact ⟨r.inv,by simp [annotate,hr,hz]⟩

theorem isSome_of_safe {e : Expr} (h : Safe e) : (annotate e).isSome := by
  obtain ⟨a,ha⟩ := annotate_of_safe e h
  simp [ha]

/-- Template substitution for the 12 birth templates gives the inherited expressions. -/
theorem birthTemplates_subst (f : EFacet) (b : Birth) :
    (birthTemplates b).map (fun t => t.subst (facetSlots f))=
      [(SectionC.LiteralStellarBirth.birthPoint f b).x,(SectionC.LiteralStellarBirth.birthPoint f b).y,
       (SectionC.LiteralStellarBirth.birthPoint f b).z,
       (SectionC.LiteralStellarBirth.side0 f b).normal.x,(SectionC.LiteralStellarBirth.side0 f b).normal.y,
       (SectionC.LiteralStellarBirth.side0 f b).normal.z,
       (SectionC.LiteralStellarBirth.side1 f b).normal.x,(SectionC.LiteralStellarBirth.side1 f b).normal.y,
       (SectionC.LiteralStellarBirth.side1 f b).normal.z,
       (SectionC.LiteralStellarBirth.side2 f b).normal.x,(SectionC.LiteralStellarBirth.side2 f b).normal.y,
       (SectionC.LiteralStellarBirth.side2 f b).normal.z] := by
  rw [← birthPointV_subst f b,← side0V_normal f b,← side1V_normal f b,← side2V_normal f b]
  rfl

/-- `StepAnn` from the inherited safety of births at a `Good` parent with a `Valid` birth. -/
theorem stepAnn_of_good (st : State) (o : Operation)
    (hg : ∀ p0 p1 p2 n, st.points o.address.parent.1=some p0 → st.points o.address.parent.2.1=some p1 →
      st.points o.address.parent.2.2=some p2 → st.normals o.address.parent=some n →
      (⟨p0,p1,p2,n⟩ : EFacet).Good)
    (hb : o.birth.Valid) : StepAnn st o := by
  intro p0 p1 p2 n h0 h1 h2 hn t ht
  have hf := hg p0 p1 p2 n h0 h1 h2 hn
  have hbs := SectionC.LiteralStellarBirth.birthPoint_safe _ _ hf hb
  obtain ⟨_,_,_,hn0,hn1,hn2⟩ := SectionC.LiteralStellarBirth.sides_safe _ _ hf hb
  have hmem : t.subst (facetSlots ⟨p0,p1,p2,n⟩)∈(birthTemplates o.birth).map
      (fun t => t.subst (facetSlots ⟨p0,p1,p2,n⟩)) := List.mem_map_of_mem ht
  rw [birthTemplates_subst] at hmem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hmem
  apply isSome_of_safe
  rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact hbs.1
  · exact hbs.2.1
  · exact hbs.2.2
  · exact hn0.1
  · exact hn0.2.1
  · exact hn0.2.2
  · exact hn1.1
  · exact hn1.2.1
  · exact hn1.2.2
  · exact hn2.1
  · exact hn2.2.1
  · exact hn2.2.2

/-- Every parent read along the keyed trajectory is `Good`, every birth `Valid`. -/
def KeyedGood : State → List Operation → Prop
  | _,[] => True
  | st,o::os => (∀ p0 p1 p2 n, st.points o.address.parent.1=some p0 → st.points o.address.parent.2.1=some p1 →
      st.points o.address.parent.2.2=some p2 → st.normals o.address.parent=some n →
      (⟨p0,p1,p2,n⟩ : EFacet).Good) ∧ o.birth.Valid ∧ ∀ st', step st o=some st' → KeyedGood st' os

theorem histAnn_of_good : ∀ (os : List Operation) (st : State), KeyedGood st os → HistAnn st os := by
  intro os
  induction os with
  | nil => intro _ _; trivial
  | cons o os ih =>
    intro st h
    exact ⟨stepAnn_of_good st o h.1 h.2.1,fun st' hs => ih st' (h.2.2 st' hs)⟩

end ConvexUnfolding.SectionI.Reg

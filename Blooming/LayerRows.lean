import Blooming.LayerGates

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

structure Line (w : X → Word) (r : X → Row) : Prop where
  gates : Gates w (fun x => (r x).gate)
  strict : Bit w (fun x => (r x).strict)
  form : Aff w blank (fun x => (r x).form)

variable {a b : X → Row}

theorem Line.plainOK {p : X → Bool} {f : X → Form} (u : Bit w p) (h : Aff w blank f) :
    Line w (fun x => plain (p x) (f x)) := ⟨.nil,u,h⟩

theorem Line.vanish (h : Line w a) : Line w (fun x => (a x).vanish) :=
  ⟨.cons .zero h.form.a₁ h.gates,h.strict,h.form.drop⟩

theorem Line.combine (h : Line w a) (k : Line w b) :
    Line w (fun x => (a x).combine (b x)) := by
  have q : Bit w (fun x => (a x).strict || (b x).strict) := by
    apply Fast.change (chooseBit h.strict (Bit.const true) k.strict)
    intro x
    simp
  exact ⟨.cons .pos h.form.a₁ (.cons .neg k.form.a₁ (h.gates.append k.gates)),q,
    (k.form.drop.times h.form.a₁).minus (h.form.drop.times k.form.a₁)⟩

theorem Line.select {t : X → Bool} (e : Bit w t) (h : Line w a) (k : Line w b) :
    Line w (fun x => if t x then a x else b x) := by
  constructor
  · simpa only [apply_ite] using Gates.select e h.gates k.gates
  · simpa only [apply_ite] using chooseBit e h.strict k.strict
  · simpa only [apply_ite] using chooseAff e h.form k.form

structure TableOK (w : X → Word) (s : X → List Row) : Prop where
  len : Len w (fun x => (s x).length)
  get : ∀ {i : X → Nat}, Len w i → ∃ a, Line w a ∧ ∀ x (h : i x < (s x).length),
      a x = (s x)[i x]

variable {s t : X → List Row}

theorem TableOK.nil : TableOK w (fun _ => []) :=
  ⟨Len.const 0,fun _ => ⟨_,Line.plainOK (Bit.const false) (Aff.of (.fixed 0)),fun _ h => by simp at h⟩⟩

theorem TableOK.one (h : Line w a) : TableOK w (fun x => [a x]) := by
  refine ⟨Len.const 1,?_⟩
  intro i _
  refine ⟨a,h,?_⟩
  intro x hx
  simp at hx
  simp [hx]

theorem TableOK.append (u : TableOK w s) (v : TableOK w t) :
    TableOK w (fun x => s x ++ t x) := by
  refine ⟨(u.len.add v.len).change (fun _ => by simp),?_⟩
  intro i e
  obtain ⟨a,p,ha⟩ := u.get e
  obtain ⟨b,q,hb⟩ := v.get (Binary.Turn.Job.minus e u.len)
  refine ⟨_, Line.select (ltBit e u.len) p q,?_⟩
  intro x hx
  rw [List.length_append] at hx
  simp only [decide_eq_true_eq]
  split
  next h => rw [List.getElem_append_left h,ha x h]
  next h => rw [List.getElem_append_right (by omega),hb x (by omega)]

end
end Bloom.Search.RealSpace.Radical.Layer

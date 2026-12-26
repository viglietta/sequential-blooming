import Blooming.LayerIndex

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

open Binary.Turn
abbrev Gate := Check × P
def atG (xs : List Gate) (i : Nat) := xs[i]?.getD (.zero,P.z)

structure Gates (w : X → Word) (g : X → List Gate) : Prop where
  len : Len w (fun x => (g x).length)
  kind : ∀ {i : X → Nat}, Len w i → Fast w (fun x => checkCode (atG (g x) (i x)).1)
  poly : ∀ {i : X → Nat}, Len w i → Poly w blank (fun x => (atG (g x) (i x)).2)

variable {a b : X → List Gate} {p : X → P}

theorem Gates.nil : Gates w (fun _ => []) :=
  ⟨Len.const 0,fun _ => Fast.const [],fun _ => .fixed 0⟩

theorem consAt (k : Gate) (l : List Gate) (i : Nat) :
    atG (k :: l) i = if 0 < i then atG l (i-1) else k := by
  cases i <;> simp [atG]

theorem appendAt {A : Type} (a b : List A) (i : Nat) (v : A) :
    (a ++ b)[i]?.getD v = if i < a.length then a[i]?.getD v else b[i-a.length]?.getD v := by
  split
  next h => rw [List.getElem?_append_left h]
  next h => rw [List.getElem?_append_right (by omega)]

theorem Gates.cons (k : Check) (b : Poly w blank p) (h : Gates w a) :
    Gates w (fun x => (k,p x)::a x) := by
  refine ⟨h.len.add (Len.const 1),?_,?_⟩
  · intro i e
    apply Fast.change ((ltBit (Len.const 0) e).branch (h.kind (Job.minus e (Len.const 1)))
      (Fast.const (checkCode k)))
    intro x
    simp only [consAt,decide_eq_true_eq]
    split <;> rfl
  intro i e
  simpa only [consAt,apply_ite,decide_eq_true_eq] using
    Poly.select (ltBit (Len.const 0) e) (h.poly (Job.minus e (Len.const 1))) b

theorem Gates.append (u : Gates w a) (v : Gates w b) :
    Gates w (fun x => a x ++ b x) := by
  refine ⟨(u.len.add v.len).change (fun _ => by simp),?_,?_⟩
  · intro i e
    apply Fast.change ((ltBit e u.len).branch (u.kind e) (v.kind (Job.minus e u.len)))
    intro x
    simp only [atG,appendAt,decide_eq_true_eq]
    split <;> rfl
  intro i e
  simpa only [atG,appendAt,apply_ite,decide_eq_true_eq] using
    Poly.select (ltBit e u.len) (u.poly e) (v.poly (Job.minus e u.len))

theorem Gates.select {t : X → Bool} (h : Bit w t) (u : Gates w a) (v : Gates w b) :
    Gates w (fun x => if t x then a x else b x) := by
  constructor
  · simpa only [apply_ite] using chooseLen h u.len v.len
  · intro i e
    apply Fast.change (h.branch (u.kind e) (v.kind e))
    intro x
    split <;> rfl
  intro i e
  have q (x : X) : (atG (if t x then a x else b x) (i x)).2 =
      if t x then (atG (a x) (i x)).2 else (atG (b x) (i x)).2 := by split <;> rfl
  simp only [q]
  exact Poly.select h (u.poly e) (v.poly e)

end
end Bloom.Search.RealSpace.Radical.Layer

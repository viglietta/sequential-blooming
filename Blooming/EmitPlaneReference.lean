import Blooming.EmitPlaneWidth

namespace Bloom.Plan.EmitPlane.Reference
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord natBits)
open SectionC.SourceRounding (floorSqrt)
open Cert Cert.Ref Cert.Ref.Tangent
open Scale (dyadic dyadic_pos dyadic_le)
noncomputable section

variable {I : Type} {w : I → Word} {p : I → ℕ} {a : I → RPoint}

theorem approx_fast (t : Len w p) (h : ∀ i, Q w (fun x => a x i)) (f : Expr Param) :
    Q w (fun x => approx (p x) (a x) f) := by
  induction f with
  | input i => exact h i
  | integer n => exact Q.const n
  | neg _ ih => exact ih.neg
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v
  | div _ _ u v =>
    apply Fast.change (u.mul v.inv)
    intro x
    simp only [approx,div_eq_mul_inv]
  | sqrt _ ih => exact ih.root t

theorem next_fast (t : Len w p) (h : ∀ i, Q w (fun x => a x i)) (i : Param) :
    Q w (fun x => next (p x) (a x) i) := by
  have z := approx_fast t h (improve i)
  exact (z.mul z).root t

private theorem trim_program {A : Type} {s t : A → Word} (u : Fast s t) :
    ∃ g, Shrink g ∧ ∀ a, g (s a) = (t a).take (s a).length := by
  obtain ⟨g,time,spec⟩ := u
  refine ⟨fun v => (g v).take v.length,⟨?_,fun v => by simp⟩,fun a => ?_⟩
  · have j := Fast.self (fun x : Word => x)
    exact ((j.call time).take j.len).done
  exact congrArg (List.take (s a).length) (spec a)

theorem transition :
    ∃ g, Shrink g ∧ ∀ p x, g (pad p x) = (pad p (next p x)).take (pad p x).length := by
  let key (i : ℕ × RPoint) := pad i.1 i.2
  obtain ⟨t,h⟩ := read (p:=Prod.fst) (a:=Prod.snd) (Fast.self key)
  have u : Fast key (fun i => pad i.1 (next i.1 i.2)) :=
    write (p:=Prod.fst) (a:=fun x => next x.1 x.2) t (next_fast (p:=Prod.fst) (a:=Prod.snd) t h)
  obtain ⟨g,sh,e⟩ := trim_program u
  exact ⟨g,sh,fun p x => e (p,x)⟩

open SectionF.RegisteredIteration (iter iter_succ_outer)

theorem iter_fast {d : ℕ} (r : AccurateStep d) (t : Len w p) :
    Fast w (fun x => pad (p x+d) (iterate (p x+d) (p x+1))) := by
  obtain ⟨g,sh,e⟩ := transition
  have j (m k : ℕ) : iter g k (pad (m+d) start) = pad (m+d) (iterate (m+d) k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iter_succ_outer,ih,e,iterate]
      apply List.take_of_length_le
      change (pad _ (iterate (m+d) (k+1))).length ≤ _
      rw [pad_size r,pad_size r]
  have a := write (a:=fun _ => start) (t.add (Len.const d)) (fun _ => Q.const _)
  exact (a.iter sh (t.add (Len.const 1))).change (fun x => j (p x) (p x+1))

def solution (m : ℕ) := iterate (m+Classical.choose rate) (m+1)

theorem solution_fast (t : Len w p) (i : Param) : Q w (fun x => solution (p x) i) :=
  (read (p:=fun x => p x + Classical.choose rate) (a:=fun x => solution (p x))
    (iter_fast (Classical.choose_spec rate) t)).2 i

theorem solution_inside (m : ℕ) : cast (solution m) ∈ region :=
  inside (Classical.choose_spec rate) m (m+1)

local instance : Fintype Param := Fintype.ofList [.u,.y,.h] (by intro i; cases i <;> simp)

theorem solution_error (m : ℕ) {a : Point} (ha : a ∈ region) (z : Tangent.Zero a) :
    dist (cast (solution m)) a ≤ rad * dyadic m :=
  accuracy (Classical.choose_spec rate) m ha z

theorem reference_program : ∃ (x : Point) (alg : ℕ → RPoint),
    Brackets bounds x ∧ Tangent.Zero x ∧
    (∀ i, Q rep (fun p => alg p i)) ∧
    ∀ p, cast (alg p) ∈ region ∧ dist (cast (alg p)) x ≤ rad * dyadic p := by
  obtain ⟨x,⟨h,z⟩,_⟩ := reference_root
  exact ⟨x,solution,h,z,solution_fast (p:=id) (Fast.self rep),
    fun p => ⟨solution_inside p,solution_error p h z⟩⟩

end
end Bloom.Plan.EmitPlane.Reference

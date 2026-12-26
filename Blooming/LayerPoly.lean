import Blooming.LayerLoop
import Blooming.UniformSignScalar
import Blooming.RealSpaceCodes

namespace Bloom.Search.RealSpace.Radical.Layer
open Bloom.Search.RealSpace.Radical.Uniform Bits Binary.Gen Complexity Bridge ConvexUnfolding SectionE.RegisteredPairMaps
open SectionI.Reg (rep)
open Bits.Machine (route)
noncomputable section
variable {X Y I J : Type} [Fintype I] [Fintype J] {w : X → Word} {v : Y → Word}

def blank (_ : X) (_ : Unit) : K := .rat 0

theorem finish {a : X → K} (h : Read w blank a) : Local w a := by
  obtain ⟨r,u,q⟩ := h
  let b : Option Unit → X × List Port → Word
    | none, z => (r z).out
    | some _, _ => token (.rat 0)
  have fast : ∀ i, Fast (key w) (b i) := by
    intro i
    cases i
    · exact u.out
    · exact Fast.const _
  apply Fast.change (casesFast u.reg b fast)
  rintro ⟨x,p⟩
  refine Eq.trans ?_ (q x p).2
  dsimp only [Reply.eval]
  cases (r (x,p)).reg <;> simp [b,blank,dead]

def Poly (w : X → Word) (f : X → I → K) (p : X → P) :=
  ∀ i : Nat, i ≤ 16 → Read w f (fun x => (p x).code.get i)

variable {p q : X → P} {f : X → I → K}
theorem Poly.plus (h : Poly w f p) (k : Poly w f q) :
    Poly w f (fun x => (p x).add (q x)) :=
  fun i m => (h i m).add (k i m)
theorem Poly.minus (h : Poly w f p) (k : Poly w f q) :
    Poly w f (fun x => (p x).sub (q x)) :=
  fun i m => (h i m).sub (k i m)

theorem Poly.times (h : Poly w f p) (k : Poly w f q) :
    Poly w f (fun x => (p x).mul (q x)) := by
  intro i m
  suffices ∀ b, b ≤ i+1 → Read w f (fun x =>
    RealSpace.Code.sum (fun j => ((p x).code.get j).mul ((q x).code.get (i-j))) b) from
    this (i+1) le_rfl
  intro b hb
  induction b with
  | zero => exact Read.zero
  | succ b ih => exact (ih (by omega)).add ((h b (by omega)).mul (k (i-b) (by omega)))

theorem Poly.lit {a : X → K} (h : Local w a) : Poly w f (fun x => P.c (a x)) := by
  intro i _
  cases i
  · exact Read.localK h
  · exact Read.zero

theorem Poly.fixed (q : ℚ) : Poly w f (fun _ => P.c (.rat q)) :=
  lit (Local.rat (q:=fun _ => q) (Fast.const _))

theorem Poly.T : Poly w f (fun _ => P.T) := by
  intro i _
  by_cases h : 1 = i
  · subst i
    exact Read.localK (Local.rat (q:=fun _ => 1) (Fast.const _))
  simp only [P.code,RealSpace.Code.Xcode,RealSpace.Code.mon,ite_eq_right h]
  exact Read.zero

theorem Poly.via (h : Poly w f p) (j : Y → X) (t : Fast v (fun y => w (j y))) :
    Poly v (fun y => f (j y)) (fun y => p (j y)) := by
  intro i e
  obtain ⟨r,u,q⟩ := h i e
  have a := Fast.self (key v)
  exact ⟨_,u.via (fun z : Y × List Port => (j z.1,z.2))
    ((t.via Prod.fst (first a)).pair (second a)),fun y => q (j y)⟩

theorem Poly.select {t : X → Bool} (e : Bit w t) (h : Poly w f p) (k : Poly w f q) :
    Poly w f (fun x => if t x then p x else q x) := by
  have know : Knows w t :=
    dispatch (e:=fun b => [b]) (fun _ _ h => (List.cons.inj h).1)
      e (fun b _ => mark b) fun _ => Fast.const _
  intro i m
  apply Read.switch know (fun b x => (if b then p x else q x).code.get i)
  intro b
  cases b
  · exact k i m
  · exact h i m

theorem Poly.localK (h : Poly w blank p) (i : Nat) (m : i ≤ 16) :
    Local w (fun x => (p x).code.get i) := finish (h i m)

end
end Bloom.Search.RealSpace.Radical.Layer

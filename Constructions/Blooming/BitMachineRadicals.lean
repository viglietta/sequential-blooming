import Blooming.BitMachineFamily

namespace Bloom.Search.RealSpace.Radical.Bits.Machine
open Complexity Bridge ConvexUnfolding SingleCut SectionE.RegisteredPairMaps GateInit
open GateAdvance (Flag Num)

def program (x : K) (l : List ℚ) : Code := (x.compile l).num.sign.code

theorem program_order {x : K} {l : List ℚ} (cover : x.roots ⊆ l) :
    order (program x l).run = x.sign := by
  rw [program,Gate.correct,Frac.sign_ok,K.compile_val cover,K.sign,x.gate_ok]
  rfl

theorem program_depth (x : K) (l : List ℚ) :
    (program x l).depth ≤ (x.height+1) * (l.length*l.length + 5*l.length + 2) := by
  have b := x.compile_depth l
  have s := (x.compile l).num.sign_depth
  rw [Nat.succ_mul]
  change (x.compile l).num.sign.depth ≤ x.height * Frac.cost l.length + Frac.cost l.length
  unfold Frac.depth at b
  have e : C.price l.length ≤ Frac.cost l.length := Nat.le_succ _
  omega

theorem program_uses (x : K) (l : List ℚ) :
    (program x l).Uses (x.inputs ++ l) := by
  have h : l ⊆ x.inputs ++ l := fun _ m => List.mem_append_right _ m
  exact (K.compile_uses (x:=x) h (fun _ m => List.mem_append_left _ m)).1.sign h

def expense (n : Nat) := n + calls ((n+1)*(n*n+5*n+2))

theorem expense_poly {p : Nat → Nat} (h : PolynomialBound p) :
    PolynomialBound (fun n => expense (p n)) :=
  h.add (((PolynomialBound.constant 2).mul
    ((h.add (PolynomialBound.constant 1)).mul
      (((h.mul h).add ((PolynomialBound.constant 5).mul h)).add (PolynomialBound.constant 2)))).add
      (PolynomialBound.constant 3))

variable {X : Type} {input : X → Word} {x : X → K} {l : X → List ℚ}

def Compact (input : X → Word) (x : X → K) (l : X → List ℚ) : Prop :=
  ∃ p : Nat → Nat, PolynomialBound p ∧
    ∀ a, let n := p (input a).length
         0 < n ∧ (x a).height ≤ n ∧ (l a).length ≤ n ∧
         FitsList n ((x a).inputs ++ l a)

theorem Compact.sized (s : Compact input x l) :
    Sized input (fun a => program (x a) (l a)) := by
  obtain ⟨p,h,f⟩ := s
  refine ⟨_,expense_poly h,?_⟩
  intro a
  obtain ⟨hu,hx,hl,fit⟩ := f a
  refine ⟨_,_,hu,fit,program_uses ..,Nat.add_le_add_left ?_ _⟩
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  refine (program_depth _ _).trans (Nat.mul_le_mul (Nat.succ_le_succ hx) ?_)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hl hl) (Nat.mul_le_mul_left _ hl)) _

theorem Compact.canonical {p : Nat → Nat} (h : PolynomialBound p)
    (f : ∀ a, let n := p (input a).length
              0 < n ∧ (x a).height ≤ n ∧ (x a).basis.length ≤ n ∧ FitsList n (x a).inputs) :
    Compact input x (fun a => (x a).basis) := by
  refine ⟨p,h,?_⟩
  intro a
  obtain ⟨hu,hx,hl,fit⟩ := f a
  refine ⟨hu,hx,hl,fun q hq => fit q ?_⟩
  rcases List.mem_append.mp hq with e|e
  · exact e
  exact (x a).roots_inputs (List.mem_dedup.mp e)

end Bloom.Search.RealSpace.Radical.Bits.Machine

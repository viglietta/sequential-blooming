import Blooming.RadicalSignLiterals
import Blooming.RadicalSignDepth

namespace Bloom.Search.RealSpace.Radical
variable {s l : List ℚ}
namespace Frac

def Uses (s : List ℚ) (x : Frac l) := x.num.Uses s ∧ x.den.Uses s

variable {x y : Frac l}

theorem Uses.of {a : C l} (h : a.Uses s) : (Frac.of a).Uses s :=
  ⟨h,C.lit_uses (one_ok s)⟩

theorem Uses.add (a : x.Uses s) (b : y.Uses s) (h : l ⊆ s) : (x.add y).Uses s :=
  ⟨(a.1.mul b.2 h).add (a.2.mul b.1 h),a.2.mul b.2 h⟩

theorem Uses.sub (a : x.Uses s) (b : y.Uses s) (h : l ⊆ s) : (x.sub y).Uses s :=
  ⟨(a.1.mul b.2 h).sub (a.2.mul b.1 h),a.2.mul b.2 h⟩

theorem Uses.mul (a : x.Uses s) (b : y.Uses s) (h : l ⊆ s) : (x.mul y).Uses s :=
  ⟨a.1.mul b.1 h,a.2.mul b.2 h⟩

theorem Uses.inv (a : x.Uses s) (h : l ⊆ s) : x.inv.Uses s :=
  ⟨a.1.mul a.2 h,(a.1.mul a.1 h).pick (a.1.sign h) (C.lit_uses (one_ok s))⟩

end Frac
end Bloom.Search.RealSpace.Radical

namespace Bloom.Search.RealSpace.K
open Radical

def inputs : K → List ℚ
  | .rat q | .root q => [q]
  | .add a b | .sub a b | .mul a b => a.inputs ++ b.inputs
  | .inv a => a.inputs

theorem roots_inputs (x : K) : x.roots ⊆ x.inputs := by
  induction x with
  | root q | rat q => simp [roots,inputs]
  | inv a ha => exact ha
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    intro q h
    rcases List.mem_append.mp h with e|e
    · exact List.mem_append_left _ (ha e)
    · exact List.mem_append_right _ (hb e)

theorem compile_uses {x : K} {s l : List ℚ} (h : l ⊆ s) (e : x.inputs ⊆ s) :
    (x.compile l).Uses s := by
  induction x with
  | rat q => exact Frac.Uses.of (C.lit_uses (mem_ok (e List.mem_cons_self)))
  | root q => exact Frac.Uses.of (C.root_uses q)
  | inv a ha => exact (ha e).inv h
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    have u := ha (fun _ m => e (List.mem_append_left _ m))
    have v := hb (fun _ m => e (List.mem_append_right _ m))
    first | exact u.add v h | exact u.sub v h | exact u.mul v h

theorem gate_uses (x : K) : x.gate.code.Uses x.inputs := by
  have h : x.basis ⊆ x.inputs := fun _ m => x.roots_inputs (List.mem_dedup.mp m)
  exact (compile_uses (x:=x) h (List.Subset.refl _)).1.sign h

theorem exact_circuit (x : K) :
    x.gate.code.run = sgn x.val ∧ x.gate.code.Uses x.inputs ∧
    x.gate.code.depth ≤ x.nodes * (x.nodes*x.nodes + 5*x.nodes + 2) :=
  ⟨x.code_ok,x.gate_uses,x.polynomial_depth⟩

end Bloom.Search.RealSpace.K

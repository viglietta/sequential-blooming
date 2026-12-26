import Blooming.RadicalSignEval
import Blooming.RadicalSignTowerDepth

namespace Bloom.Search.RealSpace.Radical
namespace Frac
variable {l : List ℚ} (x y : Frac l)

def depth := max x.num.depth x.den.depth
def cost (m : Nat) := C.price m + 1
theorem covers (m : Nat) : 2*m + 2 ≤ cost m := by
  unfold cost C.price
  omega

theorem of_depth (a : C l) : (of a).depth = a.depth := by
  simp [of,depth]

theorem add_depth : (x.add y).depth ≤ max x.depth y.depth + cost l.length := by
  have a := x.num.mul_depth y.den
  have b := x.den.mul_depth y.num
  have c := x.den.mul_depth y.den
  have p := (x.num.mul y.den).add_depth (x.den.mul y.num)
  have u := covers l.length
  simp only [depth,add]
  omega

theorem sub_depth : (x.sub y).depth ≤ max x.depth y.depth + cost l.length := by
  have a := x.num.mul_depth y.den
  have b := x.den.mul_depth y.num
  have c := x.den.mul_depth y.den
  have p := (x.num.mul y.den).sub_depth (x.den.mul y.num)
  have u := covers l.length
  simp only [depth,sub]
  omega

theorem mul_depth : (x.mul y).depth ≤ max x.depth y.depth + cost l.length := by
  have a := x.num.mul_depth y.num
  have b := x.den.mul_depth y.den
  have u := covers l.length
  simp only [depth,mul]
  omega

theorem inv_depth : x.inv.depth ≤ x.depth + cost l.length := by
  have a := x.num.mul_depth x.den
  have b := x.num.mul_depth x.num
  have c := x.num.sign_depth
  have p := (x.num.mul x.num).pick_depth (C.lit l 1) x.num.sign
  rw [C.lit_depth] at p
  have u := covers l.length
  unfold cost at *
  simp only [depth,inv]
  omega

end Frac
end Bloom.Search.RealSpace.Radical

namespace Bloom.Search.RealSpace.K
open Radical

def height : K → Nat
  | .rat _ | .root _ => 0
  | .add a b | .sub a b | .mul a b => max a.height b.height + 1
  | .inv a => a.height + 1

def nodes : K → Nat
  | .rat _ | .root _ => 1
  | .add a b | .sub a b | .mul a b => a.nodes + b.nodes + 1
  | .inv a => a.nodes + 1

theorem bounds (x : K) : x.height+1 ≤ x.nodes ∧ x.roots.length ≤ x.nodes := by
  induction x <;> simp only [height,nodes,roots,List.length_append,List.length_cons,List.length_nil] <;>
    omega

theorem basis_bound (x : K) : x.basis.length ≤ x.nodes :=
  le_trans (List.dedup_sublist x.roots).length_le x.bounds.2

theorem compile_depth (l : List ℚ) (x : K) :
    (x.compile l).depth ≤ x.height * Frac.cost l.length := by
  induction x with
  | rat q | root q => simp [compile,height,Frac.of_depth]
  | inv a h =>
    rw [compile,height,Nat.succ_mul]
    exact le_trans (Frac.inv_depth _) (Nat.add_le_add_right h _)
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    rw [compile,height,Nat.succ_mul]
    first | apply le_trans (Frac.add_depth _ _) | apply le_trans (Frac.sub_depth _ _)
          | apply le_trans (Frac.mul_depth _ _)
    apply Nat.add_le_add_right
    exact max_le (le_trans ha (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (le_trans hb (Nat.mul_le_mul_right _ (le_max_right _ _)))

theorem gate_depth (x : K) : x.gate.code.depth ≤
    (x.height+1) * (x.basis.length*x.basis.length + 5*x.basis.length + 2) := by
  have b := compile_depth x.basis x
  have s := (x.compile x.basis).num.sign_depth
  rw [Nat.succ_mul]
  change (x.compile x.basis).num.sign.depth ≤ x.height * Frac.cost x.basis.length + Frac.cost x.basis.length
  unfold Frac.depth at b
  have e : C.price x.basis.length ≤ Frac.cost x.basis.length := Nat.le_succ _
  omega

theorem polynomial_depth (x : K) :
    x.gate.code.depth ≤ x.nodes * (x.nodes*x.nodes + 5*x.nodes + 2) := by
  refine le_trans x.gate_depth (Nat.mul_le_mul x.bounds.1 ?_)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul x.basis_bound x.basis_bound)
    (Nat.mul_le_mul_left _ x.basis_bound)) _

end Bloom.Search.RealSpace.K

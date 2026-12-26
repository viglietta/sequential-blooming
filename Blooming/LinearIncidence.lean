import Blooming.LinearCost
import Blooming.MarkedDistance

namespace Bloom.Compact.Linear
open Logic
variable {m n : Nat}

open SingleCut.Marked (valid)
abbrev Row (m : Nat) := SingleCut.Marked.Node (Fin m)

def labels : Row m → List (Fin m)
  | .andNode x y z | .orNode x y z => [x.1,y.1,z.1]
variable (G : Net m)
def touched (i : Fin m) (l : List (Fin G.length)) :=
  (l.filter (fun j => decide (i ∈ labels (G.get j)))).length

def Sparse (D : Nat) := ∀ i, touched G i (List.finRange G.length) ≤ D

theorem preserved (v : Row m) {i : Fin m} {x y : Word m}
    (same : ∀ j, j ≠ i → x j = y j) (away : i ∉ labels v) :
    infl x v = infl y v := by
  cases v with
  | orNode a b c | andNode a b c =>
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false,not_or] at away
    simp only [infl,SignedLocal.score,SignedLocal.ports,same _ (Ne.symm away.1),
      same _ (Ne.symm away.2.1),same _ (Ne.symm away.2.2)]

theorem incidence {i : Fin m} {x y : Word m} (same : ∀ j, j ≠ i → x j = y j) :
    gateChanges G x y ≤ 2*touched G i (List.finRange G.length) := by
  have le (l : List (Fin G.length)) :
      diff (twin l) (gates G x) (gates G y) ≤ 2*touched G i l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons j l ih =>
      rw [addPair,touched,List.filter_cons]
      unfold touched at ih
      by_cases e : i ∈ labels (G.get j)
      · simp only [e,decide_true,ite_true,List.length_cons]
        split <;> split <;> omega
      · have eq (q : Bool) : gates G x (j,q) = gates G y (j,q) := by
          simp only [gates,preserved _ same e]
        simp only [e,eq,decide_false,ite_true,Nat.zero_add]
        exact ih
  exact le _

theorem Lipschitz {x y : Word m} {D : Nat} (s : Sparse G D)
    (f : reversal G x y) : gateChanges G x y ≤ 2*D := by
  obtain ⟨_,_,i,_,same⟩ := f
  exact Nat.le_trans (incidence G same) (Nat.mul_le_mul_left 2 (s i))

theorem per_edge (a b : Word m) {x y : Word m} {D : Nat}
    (s : Sparse G D) (f : reversal G x y) :
    charge G a b (plain x) (plain y) ≤ 14 + 4*D := by
  have := Lipschitz G s f
  rw [plain_charge G a b f.2.2]
  omega

end Bloom.Compact.Linear

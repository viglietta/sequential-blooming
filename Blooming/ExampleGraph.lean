import Blooming.MarkedDistance

namespace Bloom.Compact.Example
open Logic (Word)
open SingleCut.Marked (incoming inflow valid)
variable {n : Nat}

def edge (i : Fin n) (j : Fin 3) : Fin (3*n) := ⟨3*i.val+j.val,by omega⟩
def block (e : Fin (3*n)) : Fin n := ⟨e.val/3,by omega⟩
def port (e : Fin (3*n)) : Fin 3 := ⟨e.val%3,by omega⟩

@[simp] theorem get_edge (e : Fin (3*n)) : edge (block e) (port e) = e := by
  ext
  simp only [edge,block,port]
  omega

@[simp] theorem get_block (i : Fin n) (j : Fin 3) : block (edge i j) = i := by
  ext
  simp only [edge,block]
  omega

@[simp] theorem get_port (i : Fin n) (j : Fin 3) : port (edge i j) = j := by
  ext
  simp only [edge,port]
  omega

def vertex (i : Fin n) (head : Bool) : SingleCut.Marked.Node (Fin (3*n)) :=
  .andNode (edge i 0,head) (edge i 1,head) (edge i 2,head)

def parallel (n : Nat) : Net (3*n) :=
  (List.finRange n).flatMap fun i => [vertex i false,vertex i true]

theorem size (n : Nat) : (parallel n).length = 2*n := by
  suffices ∀ l : List (Fin n), (l.flatMap fun i => [vertex i false,vertex i true]).length =
      2*l.length by simpa [parallel] using this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih];omega

def orient (x : Word n) : Word (3*n) :=
  fun e => if port e = 0 then x (block e) else !x (block e)
def heads (x : Word (3*n)) : Word n := fun i => x (edge i 0)

@[simp] theorem recover (x : Word n) : heads (orient x) = x := by
  funext i
  simp [heads,orient]

theorem one_pair (x : Word (3*n)) (i : Fin n) :
    (2 ≤ inflow x (vertex i false) ∧ 2 ≤ inflow x (vertex i true)) ↔
      x (edge i 1) = !x (edge i 0) ∧ x (edge i 2) = !x (edge i 0) := by
  simp only [vertex,inflow,incoming]
  cases x (edge i 0) <;> cases x (edge i 1) <;> cases x (edge i 2) <;> simp

theorem legal (x : Word (3*n)) :
    valid (parallel n) x ↔ ∀ i : Fin n,
      x (edge i 1) = !x (edge i 0) ∧ x (edge i 2) = !x (edge i 0) := by
  simp only [← one_pair,valid,parallel,List.mem_flatMap,List.mem_finRange,true_and,
    List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem good (x : Word n) : valid (parallel n) (orient x) := by
  rw [legal]
  intro i
  simp [orient]

theorem unique (x : Word (3*n)) (h : valid (parallel n) x) :
    orient (heads x) = x := by
  funext e
  rw [← get_edge e]
  have w := (legal x).mp h (block e)
  generalize block e = i at *
  have rule (j : Fin 3) : orient (heads x) (edge i j) = x (edge i j) := by
    have jcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases jcases with rfl|rfl|rfl <;> simp [orient,heads,w]
  exact rule _

theorem isolated {x y : Word (3*n)} : ¬ reversal (parallel n) x y := by
  rintro ⟨hx,hy,j,ne,same⟩
  have eq : heads x = heads y := by
    funext i
    by_cases e : edge i 0 = j
    · have light := same (edge i 1) (by rw [← e];intro z; simpa using congrArg port z)
      rw [((legal x).mp hx i).1,((legal y).mp hy i).1] at light
      simpa [heads] using light
    exact same _ e
  have z := (unique x hx).symm.trans ((congrArg orient eq).trans (unique y hy))
  exact ne (congrFun z j)

theorem reach (x y : Word (3*n)) :
    SingleCut.Reach (reversal (parallel n)) x y ↔ x = y := by
  constructor
  · intro p
    cases p with
    | refl => rfl
    | step e => exact False.elim (isolated e)
  rintro rfl
  exact .refl _

end Bloom.Compact.Example

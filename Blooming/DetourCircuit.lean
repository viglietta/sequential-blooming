import Blooming.DetourDistance

namespace Bloom.Signed.Detour
open MachineGraph
open SingleCut (Instance)
open Logic (Word)
variable {n k : Nat}

open Digits (Expr)
variable {a m : Nat}

def relabel (f : Fin a → Fin m) : Expr a → Expr m
  | .leaf (.inl i) => .leaf (.inl (f i))
  | .leaf (.inr i) => .leaf (.inr (f i))
  | .const b => .const b
  | .neg p => .neg (relabel f p)
  | .conj p q => .conj (relabel f p) (relabel f q)
  | .disj p q => .disj (relabel f p) (relabel f q)

theorem relabel_eval (x y : Word m) (f : Fin a → Fin m) (p : Expr a) :
    Expr.eval x y (relabel f p) = Expr.eval (x ∘ f) (y ∘ f) p := by
  induction p with
  | leaf i => cases i <;> rfl
  | _ => simp_all only [relabel,Expr.eval]

theorem relabel_nodes (f : Fin a → Fin m) (p : Expr a) :
    (relabel f p).nodes = p.nodes := by
  induction p with
  | leaf i => cases i <;> rfl
  | _ => simp_all only [relabel,Expr.nodes]

abbrev Feed (n k : Nat) := Long.Wires (width n k) (width n k)
abbrev E (n k : Nat) := Expr (width n k)
def wiresL (u : Feed n k) := fun i : Fin (n+2) => u (i.castAdd (k+2))
def wiresR (u : Feed n k) := fun i : Fin (k+2) => u (i.natAdd (n+2))
def mainE (u : Feed n k) : E n k :=
  Long.equal (wiresR u) (fun i => .const (junk k i))
def slowE (u : Feed n k) : E n k :=
  .conj (Long.equal (wiresL u) (fun i => .const (blank n i)))
    (.conj (.neg (wiresR u 0)) (.neg (wiresR u (Fin.succ 0))))
def bridgeE (u v : Feed n k) : E n k :=
  .disj (.conj (Long.equal u (Long.fixed (source n k))) (Long.equal v (Long.fixed (low n k))))
    (.conj (Long.equal u (Long.fixed (target n k))) (Long.equal v (Long.fixed (high n k))))

def circuit (I : Instance n) (k : Nat) : E n k :=
  let u := Long.left (width n k)
  let v := Long.right (width n k)
  .disj (.conj (mainE (n:=n) (k:=k) u) (.conj (mainE (n:=n) (k:=k) v)
    (relabel (fun i => i.castAdd (k+2)) (testE I))))
    (.disj (.conj (slowE (n:=n) (k:=k) u) (.conj (slowE (n:=n) (k:=k) v)
      (relabel (fun i => i.natAdd (n+2)) (Long.expr k))))
      (.disj (bridgeE (n:=n) (k:=k) u v) (bridgeE (n:=n) (k:=k) v u)))

variable (x y : W n k) (I : Instance n)
theorem main_eval (u : Feed n k) :
    Expr.eval x y (mainE u) = true ↔ Main (Long.run x y u) := by
  rw [mainE,Long.equal_eval]; rfl

theorem slow_eval (u : Feed n k) :
    Expr.eval x y (slowE u) = true ↔ Counter (Long.run x y u) := by
  simp only [slowE,Expr.eval,Bool.and_eq_true,Long.equal_eval,Bool.not_eq_true']
  rfl

theorem bridge_eval (u v : Feed n k) :
    Expr.eval x y (bridgeE u v) = true ↔ bridge (Long.run x y u) (Long.run x y v) := by
  simp only [bridgeE,Expr.eval,Bool.and_eq_true,Bool.or_eq_true,Long.equal_eval]
  rfl

theorem circuit_eval : Expr.eval x y (circuit I k) = true ↔ Edge I x y := by
  simp only [circuit,Expr.eval,Bool.and_eq_true,Bool.or_eq_true,main_eval,slow_eval,
    bridge_eval,relabel_eval,test_eval,Long.expr_eval]
  rfl

abbrev register (k : Nat) :=
  (circuit I k).test ((tagS n).castAdd (k+2)) ((tagT n).castAdd (k+2))

theorem graph (k : Nat) : Logic.Graph (register I k) (Edge I) (source n k) (target n k) := by
  refine Digits.Expr.graph _ _ _ _ _ _ (fun a b => circuit_eval a b I) symm
    loopS loopT ?_ ?_ first last
  · change L (source n k) (tagS n) = true
    rw [fastL];simp [start]
  · change L (target n k) (tagT n) = true
    rw [fastL];simp [stop]

theorem spectrum (k r : Nat) : Logic.FeasibleCount (register I k) r ↔
    ((∃ d, Flips I d ∧ d+2 ≤ r) ∨ 2^k+1 ≤ r) ∧ r%2 = 1 := by
  rw [Logic.feasible_iff (graph I k)]
  exact and_congr_left' (distance I k r)

theorem always (k : Nat) : Puzzle (register I k) :=
  (Logic.walk_iff_edits (graph I k)).mp (detour I k).walk

end Bloom.Signed.Detour

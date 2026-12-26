import Blooming.Signed
import Bloom.Digits
namespace Bloom.Signed
open MachineGraph
open SingleCut (Instance)
open Digits (Expr)
variable {n : Nat}
abbrev E (n : Nat) := Expr (n+2)
def each {α : Type} (f : α → E n) : List α → E n
  | [] => .const true
  | a::l => .conj (f a) (each f l)
def someE {α : Type} (f : α → E n) : List α → E n
  | [] => .const false
  | a::l => .disj (f a) (someE f l)
def atBit (a : Bank n) (i : Fin n) : E n := a ⟨i.val+2,by omega⟩
def allowedE (I : Instance n) (a : Bank n) :=
  each (fun c => someE (fun l => eqE (atBit a l.1) (.const l.2)) c)
    (SingleCut.Marked.formula I.nodes)
def switchE (a b : Bank n) :=
  someE (fun i => each (fun j =>
    if j = i then .neg (eqE (atBit a j) (atBit b j))
    else eqE (atBit a j) (atBit b j)) (List.finRange n)) (List.finRange n)
def stepE (I : Instance n) (a b : Bank n) : E n :=
  .conj (allowedE I a) (.conj (allowedE I b) (switchE a b))
def initialE (I : Instance n) (a : Bank n) :=
  each (fun i => eqE (atBit a i) (.const (I.start i))) (List.finRange n)
def acceptE (I : Instance n) (a : Bank n) :=
  Expr.neg (eqE (atBit a I.marked) (.const (I.start I.marked)))
def joinE (I : Instance n) (a b : Bank n) : E n :=
  .disj (.conj (special a (start n)) (.conj (plainE b) (initialE I b)))
   (.disj (.conj (plainE a) (.conj (plainE b) (stepE I a b)))
      (.conj (plainE a) (.conj (allowedE I a) (.conj (acceptE I a) (special b (stop n))))))
def testE (I : Instance n) : E n :=
  .disj (.conj (sameE (left n) (right n)) (validE (left n)))
    (.disj (joinE I (left n) (right n)) (joinE I (right n) (left n)))

variable (x y : Node n) (I : Instance n) (a b : Bank n)

theorem each_eval {α : Type} (f : α → E n) (l : List α) :
    Expr.eval x y (each f l) = true ↔ ∀ i ∈ l, Expr.eval x y (f i) = true := by
  induction l with
  | nil => simp [each,Expr.eval]
  | cons i l ih => simp [each,Expr.eval,ih]

theorem some_eval {α : Type} (f : α → E n) (l : List α) :
    Expr.eval x y (someE f l) = true ↔ ∃ i ∈ l, Expr.eval x y (f i) = true := by
  induction l with
  | nil => simp [someE,Expr.eval]
  | cons i l ih => simp [someE,Expr.eval,ih]

theorem at_eval (i : Fin n) :
    Expr.eval x y (atBit a i) = raw (value x y a) i := rfl

theorem allowed_eval : Expr.eval x y (allowedE I a) = true ↔ ok I (raw (value x y a)) := by
  simp only [allowedE,each_eval,some_eval,eq_eval,at_eval,Expr.eval]
  rw [ok,← SingleCut.Marked.models_formula]
  rfl

theorem initial_eval :
    Expr.eval x y (initialE I a) = true ↔ raw (value x y a) = I.start := by
  simp [initialE,each_eval,eq_eval,at_eval,Expr.eval,funext_iff]

theorem neg_eval (t : E n) :
    Expr.eval x y (.neg t) = true ↔ ¬ Expr.eval x y t = true := by simp [Expr.eval]

theorem step_eval :
    Expr.eval x y (stepE I a b) = true ↔ Move I (raw (value x y a)) (raw (value x y b)) := by
  simp only [stepE,Expr.eval,Bool.and_eq_true,allowed_eval,switchE,some_eval,each_eval,
    List.mem_finRange, true_and,forall_const,Move,SingleCut.Flip]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun i => ?_
  constructor
  · intro h
    refine ⟨?_,fun j ne => ?_⟩
    · simpa only [ite_true,neg_eval,eq_eval,at_eval,ne_eq] using h i
    · simpa only [ite_eq_right ne,eq_eval,at_eval] using h j
  · rintro ⟨ne,same⟩ j
    by_cases z : j = i
    · subst j
      simpa only [ite_true,neg_eval,eq_eval,at_eval,ne_eq] using ne
    · simpa only [ite_eq_right z,eq_eval,at_eval] using same j z

theorem accept_eval :
    Expr.eval x y (acceptE I a) = true ↔ won I (raw (value x y a)) := by
  rw [acceptE,neg_eval,eq_eval,at_eval]
  rfl

theorem join_eval :
    Expr.eval x y (joinE I a b) = true ↔ link I (value x y a) (value x y b) := by
  simp only [joinE,Expr.eval,Bool.or_eq_true,Bool.and_eq_true,special_eval,plain_eval,initial_eval,
    step_eval,allowed_eval,accept_eval,link]

theorem test_eval : Expr.eval x y (testE I) = true ↔ adjacent I x y := by
  simp only [testE,Expr.eval,Bool.or_eq_true,Bool.and_eq_true,same_eval,valid_eval,join_eval]
  rfl
end Bloom.Signed

import Blooming.RealSpaceTruth

namespace Bloom.Search.RealSpace
open Spatial
namespace Sentence

def all : List Sentence → Sentence
  | [] => .pos .one
  | p::ps => .conj p (all ps)

def check (c : Check) (p : Code) :=
  match c with
  | .pos => pos p
  | .neg => pos p.neg
  | .zero => conj (neg (pos p)) (neg (pos p.neg))

def body (u : Test) :=
  if u.strict then pos u.value.code else neg (pos u.value.code.neg)

def encode (u : Test) :=
  neg (conj (all (u.gate.map fun z => check z.1 z.2.code)) (neg (body u)))

def combine (q : List Test) := all (q.map encode)

theorem all_rep {A : Type} (xs : List A) (f : A → Sentence) (g : A → Formula)
    (h : ∀ a, (f a).Rep (g a)) : (all (xs.map f)).Rep (Formula.all (xs.map g)) := by
  induction xs with
  | nil => exact .pos Code.rep_one
  | cons a as ih => exact .conj (h a) ih

theorem check_rep (c : Check) (p : P) : (check c p.code).Rep (Formula.check c p.poly) := by
  cases c
  · exact .conj (.neg (.pos p.rep)) (.neg (.pos p.rep.neg))
  · exact .pos p.rep
  exact .pos p.rep.neg

theorem body_rep (u : Test) : (body u).Rep (Formula.body u) := by
  rw [body,Formula.body]
  split
  · exact .pos u.value.rep
  exact .neg (.pos u.value.rep.neg)

theorem encode_rep (u : Test) : (encode u).Rep (Formula.encode u) :=
  .neg (.conj (all_rep u.gate _ _ (fun g => check_rep g.1 g.2)) (.neg (body_rep u)))

theorem combine_rep (q : List Test) : (combine q).Rep (Formula.combine q) :=
  all_rep q _ _ encode_rep

end Sentence

variable {n : Nat}
def exactSolve (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :=
  (systems r m s i).any fun q => (Sentence.combine q).succeeds

theorem exact_eq (r : Packet n) (m : Mode) (s : Pose n) (i : Fin n) :
    exactSolve r m s i = solve r m s i := by
  unfold exactSolve solve
  exact congrArg (List.any (systems r m s i))
    (funext fun q => (Sentence.combine_rep q).succeeds)

variable {r : Packet n} {D : Solid n}
theorem exact_iff (rep : Represents r D) (m : Mode) (s : Pose n) (i : Fin n) :
    exactSolve r m s i = true ↔ ¬ legal D m s i := by
  rw [exact_eq,solve_iff rep]

theorem exactStrict (rep : Represents r D) (s : Pose n) (i : Fin n) :
    exactSolve r .strict s i = false ↔ D.motion.Strict s i := by
  rw [exact_eq,strict rep]

theorem exactWeak (rep : Represents r D) (s : Pose n) (i : Fin n) :
    exactSolve r .weak s i = false ↔ D.motion.Weak s i := by
  rw [exact_eq,weak rep]

end Bloom.Search.RealSpace

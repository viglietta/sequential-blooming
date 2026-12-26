import Blooming.RealSpaceRemainder

namespace Bloom.Search.RealSpace.Code
open Polynomial SignType

def sgn (x : K) : SignType := if x.negative then -1 else if x.zero then 0 else 1

theorem sgn_ok (x : K) : sgn x = sign x.val := by
  rcases lt_trichotomy x.val 0 with h|h|h
  · simp [sgn,h,sign_neg h]
  · simp [sgn,h]
  simp [sgn,h.ne',h.not_gt,sign_pos h]

def left (x : Code) := (-1:SignType)^x.degree * sgn x.lead
def right (x : Code) := sgn x.lead

def chain : Nat → Code → Code → List Code
  | 0, _, _ => []
  | k+1, p, q => if p.index = none then [] else p :: chain k q (p.neg.rem q)

def sturm (p q : Code) := chain (q.cap+2) p q

def query (p q : Code) : ℤ :=
  let seq := sturm p (p.deriv.mul q)
  ((seq.map left).signVariations : ℤ) - ((seq.map right).signVariations : ℤ)

variable {a b : Code} {p q : ℝ[X]}
theorem Rep.left (u : a.Rep p) :
    a.left = sign ((-1)^p.natDegree * p.leadingCoeff) := by
  simp [Code.left,sgn_ok,u.degree,u.lead,sign_mul,sign_pow]

theorem Rep.right (u : a.Rep p) : a.right = sign p.leadingCoeff := by
  rw [Code.right,sgn_ok,u.lead]

theorem Rep.chain (u : a.Rep p) (v : b.Rep q) (fuel : Nat)
    (h : (if p = 0 then 0 else if q = 0 then 1 else 2 + q.natDegree) ≤ fuel) :
    List.Forall₂ Rep (Code.chain fuel a b) (sturmSeq p q) := by
  induction fuel generalizing p q a b with
  | zero =>
    by_cases ep : p = 0
    · simp [Code.chain,ep]
    simp [ep] at h
    split at h <;> omega
  | succ k ih =>
    simp only [Code.chain,u.zero]
    by_cases ep : p = 0
    · simp [ep]
    rw [ite_eq_right ep,sturmSeq_cons ep]
    apply List.Forall₂.cons u
    apply ih v (u.neg.rem v)
    rw [ite_eq_right ep] at h
    by_cases eq : q = 0
    · simp [eq]
    rw [ite_eq_right eq] at h ⊢
    split
    · omega
    next ne =>
      have d := natDegree_lt_natDegree ne (degree_mod_lt (-p) eq)
      omega

theorem Rep.sturm (u : a.Rep p) (v : b.Rep q) :
    List.Forall₂ Rep (Code.sturm a b) (sturmSeq p q) :=
  u.chain v _ (by have := v.bound; split_ifs <;> omega)

theorem Rep.query (u : a.Rep p) (v : b.Rep q) :
    Code.query a b = Formula.query p q := by
  have h := u.sturm (u.deriv.mul v)
  unfold Code.query Formula.query sturmSignVariations
  generalize Code.sturm a (a.deriv.mul b) = s at h ⊢
  generalize sturmSeq p (derivative p * q) = t at h ⊢
  have maps (f : Code → SignType) (g : ℝ[X] → SignType)
      (e : ∀ {x y}, x.Rep y → f x = g y) : s.map f = t.map g := by
    induction h with
    | nil => rfl
    | cons ok _ ih => exact congrArg₂ List.cons (e ok) ih
  dsimp only
  rw [maps _ _ (fun x => x.left),maps _ _ (fun x => x.right)]
  rfl

end Bloom.Search.RealSpace.Code

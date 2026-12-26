import Blooming.RealSpaceCodes
namespace Bloom.Search.RealSpace.Code
open Polynomial

def trim (a : Code) : Code :=
  let k := a.degree
  ⟨k,fun i => if i ≤ k then a.get i else .rat 0⟩

def step (a b : Code) :=
  let m := mon (a.degree-b.degree) (a.lead.mul b.lead.inv)
  (a.sub (m.mul b)).trim

def divLoop (b : Code) : Nat → Code → Code
  | 0, a => a
  | k+1, a => if a.index = none ∨ b.index = none ∨ a.degree < b.degree then a
               else divLoop b k (a.step b)

def rem (a b : Code) := (divLoop b (a.cap+1) a).trim

variable {a b : Code} {p q : ℝ[X]}

theorem Rep.trim (h : a.Rep p) : a.trim.Rep p := by
  refine ⟨h.degree.ge,fun i => ?_⟩
  dsimp only [Code.trim]
  rw [h.degree]
  split
  · exact h.eq i
  next e => simp [K.val,coeff_eq_zero_of_natDegree_lt (lt_of_not_ge e)]

noncomputable def pivot (p q : ℝ[X]) :=
  monomial (p.natDegree-q.natDegree) (p.leadingCoeff*q.leadingCoeff⁻¹)

theorem Rep.step (u : a.Rep p) (v : b.Rep q) : (a.step b).Rep (p-pivot p q*q) := by
  apply Rep.trim
  apply u.sub
  apply Rep.mul _ v
  have t := rep_mon (a.degree-b.degree) (a.lead.mul b.lead.inv)
  rw [u.degree,v.degree]
  rw [K.val,K.val,u.lead,v.lead,u.degree,v.degree] at t
  exact t

theorem shrink (hp : p ≠ 0) (hq : q ≠ 0) (h : q.natDegree ≤ p.natDegree) :
    (p-pivot p q*q).degree < p.degree := by
  have z := leadingCoeff_ne_zero.mpr hq
  apply degree_sub_lt_left _ hp
  · rw [leadingCoeff_mul,pivot,leadingCoeff_monomial,mul_assoc,inv_mul_cancel₀ z,mul_one]
  rw [degree_mul,pivot,degree_monomial _ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (inv_ne_zero z)),degree_eq_natDegree hp,degree_eq_natDegree hq,← Nat.cast_add,
    Nat.sub_add_cancel h]

theorem Rep.divLoop (v : b.Rep q) (k : Nat) (u : a.Rep p)
    (room : p ≠ 0 → p.natDegree < k) : (Code.divLoop b k a).Rep (p % q) := by
  induction k generalizing p a with
  | zero =>
    by_cases h : p = 0
    · simpa only [h,EuclideanDomain.zero_mod,Code.divLoop] using u
    exact (Nat.not_lt_zero _ (room h)).elim
  | succ k ih =>
    rw [Code.divLoop]
    split
    next stop =>
      simp only [u.zero,v.zero,u.degree,v.degree] at stop
      rcases stop with h|h|h
      · simpa only [h,EuclideanDomain.zero_mod] using u
      · simpa only [h,EuclideanDomain.mod_zero] using u
      have nz : q ≠ 0 := by rintro rfl; simp at h
      rw [(mod_eq_self_iff nz).mpr
        (lt_of_le_of_lt degree_le_natDegree ((Nat.cast_lt.mpr h).trans_eq
          (degree_eq_natDegree nz).symm))]
      exact u
    next cont =>
      simp only [u.zero,v.zero,u.degree,v.degree,not_or,not_lt] at cont
      have lt := shrink cont.1 cont.2.1 cont.2.2
      have eq : p%q = (p-pivot p q*q)%q := by
        apply mod_eq_of_dvd_sub
        rw [sub_sub_cancel]
        exact dvd_mul_left _ _
      rw [eq]
      apply ih (u.step v)
      intro ne
      exact lt_of_lt_of_le (natDegree_lt_natDegree ne lt)
        (Nat.le_of_lt_succ (room cont.1))

theorem Rep.rem (u : a.Rep p) (v : b.Rep q) : (a.rem b).Rep (p % q) :=
  (v.divLoop _ u (fun _ => Nat.lt_succ_of_le u.bound)).trim
end Bloom.Search.RealSpace.Code

import Blooming.RealSpaceSturm
import Blooming.RadicalSignEval

namespace Bloom.Search.RealSpace
open Polynomial

structure Code where
  cap : Nat
  get : Nat → K

namespace Code
structure Rep (a : Code) (p : ℝ[X]) : Prop where
  bound : p.natDegree ≤ a.cap
  eq : ∀ i, (a.get i).val = p.coeff i

def const (c : K) : Code := ⟨0,fun i => if i = 0 then c else .rat 0⟩
def mon (n : Nat) (c : K) : Code := ⟨n,fun i => if n = i then c else .rat 0⟩
def Xcode : Code := mon 1 (.rat 1)
def one : Code := const (.rat 1)
def zero : Code := const (.rat 0)
def add (a b : Code) : Code := ⟨max a.cap b.cap,fun i => (a.get i).add (b.get i)⟩
def sub (a b : Code) : Code := ⟨max a.cap b.cap,fun i => (a.get i).sub (b.get i)⟩
def neg (a : Code) : Code := zero.sub a

def sum (u : Nat → K) : Nat → K
  | 0 => .rat 0
  | n+1 => (sum u n).add (u n)

def mul (a b : Code) : Code := ⟨a.cap+b.cap,fun i =>
  sum (fun j => (a.get j).mul (b.get (i-j))) (i+1)⟩

def deriv (a : Code) : Code :=
  ⟨a.cap-1,fun i => (a.get (i+1)).mul (.rat (i+1))⟩

theorem sum_val (u : Nat → K) (n : Nat) :
    (sum u n).val = ∑ i ∈ Finset.range n, (u i).val := by
  induction n <;> simp [sum,K.val,Finset.sum_range_succ, *]

variable {a b : Code} {p q : ℝ[X]}
theorem rep_const (c : K) : (const c).Rep (C c.val) := by
  refine ⟨by simp [const],fun i => ?_⟩
  by_cases h : i = 0 <;> simp [const,coeff_C,h,K.val]

theorem rep_mon (n : Nat) (c : K) : (mon n c).Rep (monomial n c.val) := by
  refine ⟨natDegree_monomial_le _, fun i => ?_⟩
  by_cases h : n = i <;> simp [mon,coeff_monomial,h,K.val]

theorem rep_X : Xcode.Rep X := by
  simpa [K.val,Xcode,monomial_one_one_eq_X] using rep_mon 1 (.rat 1)
theorem rep_one : one.Rep 1 := by simpa [K.val,one] using rep_const (.rat 1)
theorem rep_zero : zero.Rep 0 := by simpa [K.val,zero] using rep_const (.rat 0)

theorem Rep.add (h : a.Rep p) (g : b.Rep q) : (a.add b).Rep (p+q) :=
  ⟨(natDegree_add_le p q).trans (max_le_max h.bound g.bound),
    fun i => by simp [Code.add,K.val,h.eq,g.eq]⟩
theorem Rep.sub (h : a.Rep p) (g : b.Rep q) : (a.sub b).Rep (p-q) :=
  ⟨(natDegree_sub_le p q).trans (max_le_max h.bound g.bound),
    fun i => by simp [Code.sub,K.val,h.eq,g.eq]⟩
theorem Rep.neg (h : a.Rep p) : a.neg.Rep (-p) := by
  simpa only [Code.neg,zero_sub] using rep_zero.sub h

theorem Rep.mul (h : a.Rep p) (g : b.Rep q) : (a.mul b).Rep (p*q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.bound g.bound),fun i => ?_⟩
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => p.coeff j * q.coeff k)]
  simp [Code.mul,sum_val,K.val,h.eq,g.eq]

theorem Rep.deriv (h : a.Rep p) : a.deriv.Rep (derivative p) := by
  refine ⟨(natDegree_derivative_le p).trans (Nat.sub_le_sub_right h.bound _),fun i => ?_⟩
  simp [Code.deriv,coeff_derivative,K.val,h.eq]

def support (a : Code) := (List.range (a.cap+1)).filter fun i => !(a.get i).zero
def index (a : Code) := a.support.max?
def degree (a : Code) := a.index.getD 0
def lead (a : Code) := a.get a.degree

theorem Rep.support (h : a.Rep p) (i : Nat) : i ∈ a.support ↔ p.coeff i ≠ 0 := by
  simp only [Code.support,List.mem_filter,List.mem_range,Bool.not_eq_true',
    ← Bool.not_eq_true,K.zero_iff,h.eq]
  exact ⟨fun e => e.2,fun e => ⟨Nat.lt_succ_of_le
    ((le_natDegree_of_ne_zero e).trans h.bound),e⟩⟩

theorem Rep.index (h : a.Rep p) (ne : p ≠ 0) : a.index = some p.natDegree := by
  rw [Code.index,List.max?_eq_some_iff]
  exact ⟨(h.support _).mpr (leadingCoeff_ne_zero.mpr ne),
    fun i hi => le_natDegree_of_ne_zero ((h.support i).mp hi)⟩

theorem Rep.zero (h : a.Rep p) : a.index = none ↔ p = 0 := by
  constructor
  · intro e
    by_contra ne
    rw [h.index ne] at e
    contradiction
  intro eq
  have z : a.support = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i
    simp [h.support,eq]
  simp [Code.index,z]

theorem Rep.degree (h : a.Rep p) : a.degree = p.natDegree := by
  by_cases ne : p = 0
  · simp [Code.degree,h.zero.mpr ne,ne]
  simp [Code.degree,h.index ne]

theorem Rep.lead (h : a.Rep p) : a.lead.val = p.leadingCoeff := by
  rw [Code.lead,h.eq,h.degree,leadingCoeff]

end Code

def P.code : P → Code
  | .c x => Code.const x
  | .T => .Xcode
  | .add x y => x.code.add y.code
  | .sub x y => x.code.sub y.code
  | .mul x y => x.code.mul y.code

theorem P.rep (p : P) : p.code.Rep p.poly := by
  induction p with
  | c k => exact Code.rep_const k
  | T => exact Code.rep_X
  | add _ _ x y => exact x.add y
  | sub _ _ x y => exact x.sub y
  | mul _ _ x y => exact x.mul y

end Bloom.Search.RealSpace

import Blooming.RadicalSignFraction

namespace Bloom.Search.RealSpace.K
open Radical

def roots : K → List ℚ
  | .rat _ => []
  | .root q => [q]
  | .add a b | .sub a b | .mul a b => a.roots ++ b.roots
  | .inv a => a.roots

def basis (x : K) : List ℚ := x.roots.dedup

def compile (l : List ℚ) : K → Frac l
  | .rat q => .of (C.lit l q)
  | .root q => .of (C.root l q)
  | .add a b => (a.compile l).add (b.compile l)
  | .sub a b => (a.compile l).sub (b.compile l)
  | .mul a b => (a.compile l).mul (b.compile l)
  | .inv a => (a.compile l).inv

theorem compile_val {l : List ℚ} {x : K} (h : x.roots ⊆ l) : (x.compile l).val = x.val := by
  induction x with
  | rat q => simp [compile,K.val]
  | root q =>
    have mem : q ∈ l := h (by simp [roots])
    rw [compile,K.val,Frac.of_val,C.root_val mem]
  | inv a ih => rw [compile,K.val,Frac.inv_val,ih h]
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    have u : a.roots ⊆ l := fun _ m => h (List.mem_append_left _ m)
    have v : b.roots ⊆ l := fun _ m => h (List.mem_append_right _ m)
    simp only [compile,K.val,Frac.add_val,Frac.sub_val,Frac.mul_val,ha u,hb v]

def gate (x : K) := (x.compile x.basis).num.sign

def sign (x : K) : Ordering :=
  let q := x.gate.value
  if q < 0 then .lt else if q = 0 then .eq else .gt

def positive (x : K) : Bool := x.sign == .gt
def negative (x : K) : Bool := x.sign == .lt
def zero (x : K) : Bool := x.sign == .eq

theorem gate_ok (x : K) : x.gate.value = sgn x.val := by
  rw [gate,Frac.sign_ok,compile_val]
  exact fun _ h => List.mem_dedup.mpr h

theorem code_ok (x : K) : x.gate.code.run = sgn x.val := x.gate.correct.trans x.gate_ok

theorem sign_spec (x : K) :
    (x.sign = .lt ↔ x.val < 0) ∧ (x.sign = .eq ↔ x.val = 0) ∧
    (x.sign = .gt ↔ 0 < x.val) := by
  unfold sign
  rw [gate_ok]
  rcases lt_trichotomy x.val 0 with h|h|h
  · norm_num [sgn_neg h,h,h.ne,h.not_gt]
  · norm_num [h]
  · norm_num [sgn_pos h,h,h.ne',h.not_gt]

@[simp] theorem positive_iff (x : K) : x.positive = true ↔ 0 < x.val := by
  rw [positive,beq_iff_eq,x.sign_spec.2.2]

@[simp] theorem negative_iff (x : K) : x.negative = true ↔ x.val < 0 := by
  rw [negative,beq_iff_eq,x.sign_spec.1]

@[simp] theorem zero_iff (x : K) : x.zero = true ↔ x.val = 0 := by
  rw [zero,beq_iff_eq,x.sign_spec.2.1]

end Bloom.Search.RealSpace.K

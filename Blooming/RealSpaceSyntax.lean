import Blooming.SearchReal
import Blooming.RealSpaceSqrt

namespace Bloom.Search.RealSpace
open Spatial

inductive K where
  | rat (q : ℚ)
  | root (q : ℚ)
  | add (x y : K)
  | sub (x y : K)
  | mul (x y : K)
  | inv (x : K)

noncomputable def K.val : K → ℝ
  | rat q => q
  | root q => Real.sqrt q
  | add x y => x.val + y.val
  | sub x y => x.val - y.val
  | mul x y => x.val * y.val
  | inv x => x.val⁻¹

inductive P where
  | c (k : K)
  | T
  | add (x y : P)
  | sub (x y : P)
  | mul (x y : P)

def P.z := c (.rat 0)
def P.o := c (.rat 1)
def P.two := c (.rat 2)

noncomputable def P.val (t : Time) : P → ℝ
  | c k => k.val
  | T => t.val
  | add x y => x.val t + y.val t
  | sub x y => x.val t - y.val t
  | mul x y => x.val t * y.val t

def P.deg : P → Nat
  | c _ => 0
  | T => 1
  | add x y | sub x y => max x.deg y.deg
  | mul x y => x.deg + y.deg

structure Form where
  a : P
  b : P
  c : P
  d : P

namespace Form
def of (q : P) : Form := ⟨.z,.z,.z,q⟩
def X : Form := ⟨.o,.z,.z,.z⟩
def Y : Form := ⟨.z,.o,.z,.z⟩
def Z : Form := ⟨.z,.z,.o,.z⟩
def add (x y : Form) : Form :=
  ⟨x.a.add y.a,x.b.add y.b,x.c.add y.c,x.d.add y.d⟩
def sub (x y : Form) : Form :=
  ⟨x.a.sub y.a,x.b.sub y.b,x.c.sub y.c,x.d.sub y.d⟩
def mul (x : Form) (r : P) : Form :=
  ⟨r.mul x.a,r.mul x.b,r.mul x.c,r.mul x.d⟩
def drop (x : Form) : Form := ⟨x.b,x.c,.z,x.d⟩
def Bound (x : Form) (k : Nat) :=
  x.a.deg ≤ k ∧ x.b.deg ≤ k ∧ x.c.deg ≤ k ∧ x.d.deg ≤ k
noncomputable def val (x : Form) (t : Time) (v : V) :=
  x.a.val t * v.1 + x.b.val t * v.2.1 + x.c.val t * v.2.2 + x.d.val t

variable (t : Time) (v : V) (x y : Form) (r : P)
@[simp] theorem val_of : (of r).val t v = r.val t := by simp [val,of,P.z,P.val,K.val]
@[simp] theorem val_add : (x.add y).val t v = x.val t v + y.val t v := by
  simp only [add,val,P.val]; ring
@[simp] theorem val_sub : (x.sub y).val t v = x.val t v - y.val t v := by
  simp only [sub,val,P.val]; ring
@[simp] theorem val_mul : (x.mul r).val t v = r.val t * x.val t v := by
  simp only [mul,val,P.val]; ring
@[simp] theorem val_zero : x.val t 0 = x.d.val t := by simp [val]
theorem peel (u : ℝ) :
    x.val t (u,v.1,v.2.1) = x.a.val t * u + x.drop.val t v := by
  simp [drop,val,P.z,P.val,K.val]; ring

variable {x y r} {j k l : Nat}
theorem Bound.up (h : x.Bound k) (e : k ≤ l) : x.Bound l := by
  unfold Bound at *; omega
theorem Bound.of (h : r.deg ≤ k) : (Form.of r).Bound k := by simp [Bound,Form.of,P.z,P.deg,h]
theorem Bound.add (h : x.Bound k) (g : y.Bound k) : (x.add y).Bound k := by
  simp only [Bound,Form.add,P.deg] at *; omega
theorem Bound.sub (h : x.Bound k) (g : y.Bound k) : (x.sub y).Bound k := by
  simp only [Bound,Form.sub,P.deg] at *; omega
theorem Bound.mul (h : x.Bound k) (e : r.deg ≤ j) (s : j+k ≤ l) : (x.mul r).Bound l := by
  simp only [Bound,Form.mul,P.deg] at *; omega
theorem Bound.drop (h : x.Bound k) : x.drop.Bound k := by
  simp only [Bound,Form.drop,P.z,P.deg] at *; omega
end Form

end Bloom.Search.RealSpace

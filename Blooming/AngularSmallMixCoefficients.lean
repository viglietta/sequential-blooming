import Blooming.AngularSmallRoundLower

namespace Bloom.Plan.EmitPlane.Instrument.Blend
open Compact.Emit Search.Binary.Gen Angular.Fan Angular.Fan.Round
open ConvexUnfolding.SectionC.SourceRounding
noncomputable section
variable {c : ℚ} {v : Fixed} {p : Nat} {y z : ℚ}

def parentMag (p : Nat) := invMag 19395369 p
def axisMag (p : Nat) := floorSqrt 229 p

def A (p : Nat) (y : ℚ) :=
  parentMag p * ((1-y*y)*(81*axisMag p)+8460*y)

def j (p : Nat) (y : ℚ) := A p y / (A p y + 2*y)

def turnBy (c : ℚ) (v : Fixed) := 3*(Logic.M (register v):ℚ) * step c v ^ 4 / 4000

def add (y q : ℚ) := (y+q)/(1-y*q)

def r (c : ℚ) (v : Fixed) (y : ℚ) := j (digits c v) y
def l (c : ℚ) (v : Fixed) (y : ℚ) := j (digits c v) (add y (turnBy c v))

theorem turn_time (c : ℚ) : Q encode (turnBy c) :=
  quotient (((Q.const 3).mul magnitude).mul (power (step_time c) 4)) (Q.const 4000)

theorem j_time {x : Fixed → ℚ} (c : ℚ) (h : Q encode x) :
    Q encode (fun v => j (digits c v) (x v)) := by
  have m : Q encode (fun v => parentMag (digits c v)) :=
    fast (Q.const 19395369) (digits_time c)
  have k : Q encode (fun v => axisMag (digits c v)) :=
    (Q.const 229).root (digits_time c)
  have a := m.mul ((((Q.const 1).sub (h.mul h)).mul ((Q.const 81).mul k)).add
    ((Q.const 8460).mul h))
  exact quotient a (a.add ((Q.const 2).mul h))

theorem quick {x : Fixed → ℚ} (c : ℚ) (h : Q encode x) :
    Q encode (fun v => l c v (x v)) ∧ Q encode (fun v => r c v (x v)) :=
  ⟨j_time c (quotient (h.add (turn_time c)) ((Q.const 1).sub (h.mul (turn_time c)))),j_time c h⟩

theorem parent (p : Nat) (g : 60 ≤ p) :
    22706/10^8 ≤ (parentMag p:ℝ) ∧ (parentMag p:ℝ) ≤ 22707/10^8 := by
  have t : 19395369 ≤ ((19395369:ℚ):ℝ) ∧ ((19395369:ℚ):ℝ) ≤ 19395369 := by norm_num
  apply interval g t <;> norm_num

theorem axis (p : Nat) (g : 60 ≤ p) :
    15 ≤ (axisMag p:ℝ) ∧ (axisMag p:ℝ) ≤ 16 := by
  have m := root_error 229 p (by norm_num)
  rw [Rat.cast_ofNat] at m
  have z := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 229)
  have k : 151/10 ≤ Real.sqrt 229 ∧ Real.sqrt 229 ≤ 16 := by
    constructor <;> nlinarith only [Real.sqrt_nonneg 229,z]
  unfold axisMag
  constructor <;> linarith only [m,k,grid g]

def Good (y : ℝ) := 39/1000 ≤ y ∧ y ≤ 42/1000

theorem coeff (g : 60 ≤ p) (h : Good y) :
    34/100 ≤ (A p y:ℝ) ∧ (A p y:ℝ) ≤ 39/100 := by
  have e := between (by norm_num) (by norm_num) h h
  have a : 99/100 ≤ 1-(y:ℝ)*y ∧ 1-(y:ℝ)*y ≤ 1 := by
    constructor <;> linarith only [e]
  have b : 81*15 ≤ (81:ℝ)*axisMag p ∧ (81:ℝ)*axisMag p ≤ 81*16 := by
    constructor <;> linarith only [axis p g]
  have m := between (by norm_num) (by norm_num) a b
  have d : 1530 ≤ (1-(y:ℝ)*y)*(81*(axisMag p:ℝ))+8460*y ∧
      (1-(y:ℝ)*y)*(81*(axisMag p:ℝ))+8460*y ≤ 1660 := by
    constructor <;> linarith only [m,h.1,h.2]
  unfold A
  push_cast
  constructor <;> linarith only [between (by norm_num) (by norm_num) (parent p g) d]

theorem weight (g : 60 ≤ p) (h : Good y) :
    0 ≤ (j p y:ℝ) ∧ (j p y:ℝ) ≤ 999/1000 := by
  have a := coeff g h
  have z : 0 < (A p y:ℝ)+2*y := by linarith only [a,h.1]
  unfold j
  push_cast
  rw [le_div_iff₀ z,div_le_iff₀ z]
  constructor <;> linarith only [a,h.1]

end
end Bloom.Plan.EmitPlane.Instrument.Blend

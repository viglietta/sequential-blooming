import Blooming.EmitPlaneWords

namespace Bloom.Plan.EmitPlane.Instrument
open Search.Binary.Gen Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps
open SectionI.Reg (rep ratWord)
open SectionF.RegisteredListFold (encodeList nthWord_polyTime nthWord_spec)
open Compact.Emit
open Target (PointQ)
open Cert.Ref.Axes (Group)
noncomputable section

variable {X : Type} {w : X → Word} {a b : X → ℚ} {c : X → Bool}

theorem select (e : Bit w c) (u : Q w a) (v : Q w b) :
    Q w (fun x => if c x then a x else b x) := by
  apply Fast.change (e.branch u v)
  intro x
  dsimp only
  split <;> rfl

theorem power (v : Q w a) (k : ℕ) : Q w (fun x => a x ^ k) := by
  induction k with
  | zero => exact (Q.const 1).change fun x => by simp
  | succ k ih => exact (ih.mul v).change fun x => by simp only [pow_succ]

theorem magnitude : Q encode (fun v => (Logic.M (register v) : ℚ)) := by
  have a := (from_unary data_time).add (Q.const 1)
  apply Fast.change ((Q.const 5).mul ((Q.const 20000000).mul (total_time.mul (a.mul a))))
  intro v
  simp only [Logic.M,Logic.fifth,Logic.sq,Int.cast_mul,Int.cast_add,Int.cast_natCast,
    Int.cast_ofNat,Int.cast_one]

theorem scale : Q encode (fun v => (MachineGraph.scaleBudget (register v) : ℚ)) := by
  have a := (from_unary data_time).add (Q.const 1)
  apply Fast.change (((Q.const (10^12)).mul (power a 5)).mul (total_time.add (Q.const 1)))
  intro v
  simp only [MachineGraph.scaleBudget,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_one]

def step (c : ℚ) (v : Fixed) := c * ((MachineGraph.scaleBudget (register v) : ℚ)^2)⁻¹

theorem step_time (c : ℚ) : Q encode (step c) := (Q.const c).mul (power scale 2).inv

theorem small {c : ℚ} (hc : 0 < c) (one : c ≤ 1) (v : Fixed) :
    Scale.Small (MachineGraph.scaleBudget (register v)) c (step c v) := by
  have h : (1:ℝ) ≤ MachineGraph.scaleBudget (register v) := by
    exact_mod_cast Scale.terminal_budget (register v)
  have p : (0:ℝ) < MachineGraph.scaleBudget (register v) := by linarith only [h]
  refine ⟨h,by exact_mod_cast one,?_,?_⟩
  · rw [step]
    push_cast
    positivity
  rw [step]
  push_cast
  apply le_of_eq
  field_simp

def spacing (v : Fixed) := ((Logic.H (register v) : ℚ))⁻¹

theorem spacing_time : Q encode spacing := by
  have a := (from_unary data_time).add (Q.const 1)
  apply Fast.change ((Q.const 10000).mul (a.mul a)).inv
  intro v
  simp only [spacing,Logic.H,Logic.sq,Int.cast_mul,Int.cast_add,Int.cast_natCast,
    Int.cast_ofNat,Int.cast_one]

def groupAt (x : Hit) := group (d:=x.1) (atSite x)
def valueAt (x : Hit) := weight (d:=x.1) (atSite x)
def price (x : Hit) :=
  if groupAt x = .aux then valueAt x else (Logic.M (register x.1) : ℚ)
def extraL (x : Hit) :=
  if groupAt x = .aux then (0:ℚ) else
    (valueAt x + (if feeX (d:=x.1) (atSite x) then 1/4 else 0)) *
      (Logic.M (register x.1) : ℚ)⁻¹
def extraU (x : Hit) :=
  if groupAt x = .aux then (0:ℚ) else
    (valueAt x - (if feeY (d:=x.1) (atSite x) then 1/4 else 0)) *
      (Logic.M (register x.1) : ℚ)⁻¹

theorem price_time : Q input price := by
  apply Fast.change (select (kind_time .aux) read_weight (magnitude.lift size))
  intro x
  cases h : group (d:=x.1) (atSite x) <;> simp [price,groupAt,valueAt,h]

theorem extraL_time : Q input extraL := by
  have p := select x_time (Q.const (1/4)) (Q.const 0)
  apply Fast.change (select (kind_time .aux) (Q.const 0)
    ((read_weight.add p).mul (magnitude.inv.lift size)))
  intro x
  simp [extraL,groupAt,valueAt]

theorem extraU_time : Q input extraU := by
  have p := select y_time (Q.const (1/4)) (Q.const 0)
  apply Fast.change (select (kind_time .aux) (Q.const 0)
    ((read_weight.sub p).mul (magnitude.inv.lift size)))
  intro x
  simp [extraU,groupAt,valueAt]

end
end Bloom.Plan.EmitPlane.Instrument

import Blooming.EmitPlaneAux
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

variable (x : RPoint) (p : ℕ) (q : ℚ)

theorem blend_j (w : E) (y : ℚ) (h : read (aux x p q) w = y) :
    read (aux x p q) (turn w) = (Blend.j p y:ℝ) := by
  simp only [turn,read_div,read_add,read_sub,read_mul,read_k,read_one,
    read_ofNat (aux x p q) 81,read_ofNat (aux x p q) 8460,read_ofNat (aux x p q) 2,
    Blend.j,Blend.A,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,
    Rat.cast_ofNat,h]
  rfl

theorem blend_shift :
    read (aux x p q) bend = (Blend.add (x .y) q:ℝ) := by
  simp only [bend,read_div,read_add,read_sub,read_mul,read_k,read_one,
    Blend.add,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_one]
  rfl

theorem angle_eq {m : ℕ} (b : Seed m) (h : b.u = x .u) :
    read (aux x p q) cotE = (cot (half (normalize b p) (x .h)):ℝ) := by
  simp only [cotE,halfE,fullE,sinE,cosE,read_add,read_sub,read_mul,read_div,read_k,read_one,
    read_ofNat (aux x p q) 2151293580,read_ofNat (aux x p q) 349116642,
    read_ofNat (aux x p q) 983047752000,read_ofNat (aux x p q) 2]
  simp only [cot,half,Round.full,sine,cosine,Round.normalize,h,Rat.cast_inv,Rat.cast_add,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv]
  rfl

def signals (c : ℚ) (v : Fixed) :=
  aux (agent c v) (digits c v) (Blend.turnBy c v)

theorem read_eq (c : ℚ) (v : Fixed) :
    read (signals c v) cotE = raw c v .cot := by
  let y := agent c v
  let d := Blend.applyTo c v (parameters (digits c v) y) (y .y)
  exact angle_eq y (digits c v) (Blend.turnBy c v) (Instrument.raw c v d) rfl

theorem alpha_eq (c : ℚ) (v : Fixed) :
    read (signals c v) (cotE-beta) = raw c v .alpha := by
  rw [read_sub,read_eq]
  rfl

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

import Blooming.EmitPlaneRatios
namespace Bloom.Plan.EmitPlane.Instrument.Forge.Static
open Spatial Target Pattern
open Trace (Flag)
noncomputable section

open Compact.Emit Angular.Fan Angular.Fan.Round
open Cert.Ref Cert.Ref.Tangent
open Reference (RPoint)

def Little (x : ℝ) := |x| ≤ 1/10^25

theorem little {x : ℝ} (h : Little x) : (between (-1) 1 25).Holds (x*Cert.grid) := by
  norm_num [Cert.Box.Holds,between,Cert.grid]
  constructor <;> linarith only [abs_le.mp h]

theorem short_aux {n : ℕ} (b : Seed n)
    (u : 0 < (b.t:ℝ)) (m : (b.t:ℝ) ≤ 1/10^50)
    (q : (b.csc:ℝ) ≤ 2) (qp : 0 < (b.csc:ℝ)) :
    0 < (b.κ:ℝ) ∧ 0 < (b.η:ℝ) ∧
    Little b.κ ∧ Little b.η ∧ Little b.taper ∧ Little ((b.taper:ℝ)/b.κ) := by
  have f : (b.κ:ℝ) = (b.t:ℝ)^3 := by simp [Seed.κ];ring
  have k : 0 < (b.κ:ℝ) := by rw [f]; exact pow_pos u 3
  have h : (b.κ:ℝ) ≤ 1/10^50 := by
    apply le_trans _ m
    rw [f]
    simpa using pow_le_pow_of_le_one u.le (m.trans (by norm_num)) (by decide : 1 ≤ 3)
  have e : (b.η:ℝ) = (b.κ:ℝ)*b.κ := Rat.cast_mul ..
  have r : 0 < (b.η:ℝ) := by rw [e]; exact mul_pos k k
  have e' : (b.η:ℝ) ≤ b.κ := e.le.trans (mul_le_of_le_one_right k.le (h.trans (by norm_num)))
  have z : 0 < (b.taper:ℝ) := by rw [Seed.taper,Rat.cast_mul]; exact mul_pos r qp
  have f : (b.taper:ℝ) = (b.η:ℝ)*b.csc := Rat.cast_mul ..
  have g : (b.taper:ℝ)/b.κ = (b.κ:ℝ)*b.csc := by
    rw [f,e]
    field_simp
  refine ⟨k,r,?_,?_,?_,?_⟩
  · rw [Little,abs_of_pos k]
    linarith only [h]
  · rw [Little,abs_of_pos r]
    linarith only [h,e']
  · rw [Little,abs_of_pos z,f]
    linarith only [h,e',mul_le_mul_of_nonneg_left q r.le]
  rw [Little,g,abs_of_pos (mul_pos k qp)]
  linarith only [h,mul_le_mul_of_nonneg_left q k.le]

def cscE := (1+halfE*halfE)/(2*halfE)
variable (x : RPoint) (p : ℕ) (q : ℚ)
theorem sine_eq {m : ℕ} (b : Seed m) (h : b.u = x .u) :
    read (aux x p q) cscE = (csc (half (normalize b p) (x .h)):ℝ) := by
  simp only [cscE,halfE,fullE,sinE,cosE,read_add,read_sub,read_mul,read_div,read_k,read_one,
    read_ofNat (aux x p q) 2151293580,read_ofNat (aux x p q) 349116642,
    read_ofNat (aux x p q) 983047752000,read_ofNat (aux x p q) 2]
  simp only [csc,half,Round.full,sine,cosine,Round.normalize,h,Rat.cast_inv,Rat.cast_add,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv]
  rfl

theorem csc_eq (c : ℚ) (v : Fixed) :
    read (signals c v) cscE = ((output c v).csc:ℝ) := by
  let y := agent c v
  let d := Blend.applyTo c v (parameters (digits c v) y) (y .y)
  exact sine_eq y (digits c v) (Blend.turnBy c v) (Instrument.raw c v d) rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem csc_check {a : Input} (h : Cert.Brackets angles a) :
    0 < read a cscE ∧ read a cscE ≤ 2 := by
  have u : Cert.Expr.positive angles cscE = true := by decide +kernel
  have v : Cert.Expr.positive angles (2-cscE) = true := by decide +kernel
  have n : 0 < read a (2-cscE) := Cert.Expr.pos Cert.realRoot h v
  rw [read_sub,read_ofNat a 2] at n
  exact ⟨Cert.Expr.pos Cert.realRoot h u,(sub_pos.mp n).le⟩

variable {c : ℚ} (pos : 0 < c) (lim : c ≤ limit)
include pos lim

theorem supply (v : Fixed) : 0 < ((output c v).csc:ℝ) ∧ ((output c v).csc:ℝ) ≤ 2 := by
  have ct : (c:ℝ) ≤ (limit:ℝ) := by exact_mod_cast lim
  norm_num [limit] at ct
  have z := Blend.turn_bounds pos (lim.trans limit_le) v
  have m := (Instrument.small pos (lim.trans (limit_le.trans (by norm_num))) v).tiny
  have s : |(Blend.turnBy c v:ℝ)| ≤ 1/10^25 := by
    rw [abs_of_pos z.1]
    linarith only [m,z,ct]
  have e : 80 ≤ digits c v := by unfold digits demand;omega
  have g : Cert.Brackets angles (signals c v) := data_bound (agent_ok c v) e s

  rw [← csc_eq]
  exact csc_check g

theorem delay (v : Fixed) :
    let b := output c v
    0 < (b.κ:ℝ) ∧ 0 < (b.η:ℝ) ∧
    Little b.κ ∧ Little b.η ∧ Little b.taper ∧ Little ((b.taper:ℝ)/b.κ) := by
  have t := Instrument.small pos (lim.trans (limit_le.trans (by norm_num))) v
  have h : (c:ℝ) ≤ (limit:ℝ) := by exact_mod_cast lim
  have w : (c:ℝ) ≤ 1/10^50 := h.trans (by norm_num [limit])
  have r := supply pos lim v
  exact short_aux (output c v) t.pos (t.tiny.trans w) r.2 r.1

end
end Bloom.Plan.EmitPlane.Instrument.Forge.Static

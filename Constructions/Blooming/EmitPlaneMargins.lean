import Blooming.AngularSmallSenseReadout
import Blooming.AngularSmallSenseStates
import Blooming.EmitPlaneWork
namespace Bloom.Plan.MeshCert.Accuracy
open Filter Topology Spatial
open EmitPlane EmitPlane.Instrument Angular.Sense
open Angular.Sense.Local (dim body viewed)
open Cert.Ref.Panel (U pt eval)
open Cert.Ref (bounds)
open Realize (arm)
open Reference (truth)
noncomputable section
variable {α : Type} {ℱ : Filter α} {c : α → ℚ} {X : α → Sample} {v : PhysicalTest.Point}
namespace Release
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Scale (eps nu)

open Compact.Emit (graph)
set_option maxRecDepth 4096
open Reading (ideal)
variable {z : ℚ} {b : Compact.Emit.Fixed} {d : Bits b}

theorem budget (p : 0 < z) (b : Compact.Emit.Fixed) :
    0 < eps (τ z b) ∧ eps (τ z b) ≤ Angular.Sense.mark z b ∧ Angular.Sense.mark z b ≤ travel z b := by
  have e : 0 < eps (τ z b) := (rates p b).positive
  have m : (1:ℝ) ≤ Logic.M (register b) := by
    have t : 0 < Logic.M (register b) := by exact_mod_cast M_pos b
    exact_mod_cast (show 1 ≤ Logic.M (register b) from t)
  have u : (Logic.M (register b):ℝ) ≤ cap b := by
    unfold cap
    linarith only [(Scale.ranges (register b)).2.2.2.2,Nat.cast_nonneg (α:=ℝ) (Logic.K (register b))]
  exact ⟨e,le_mul_of_one_le_left e.le m,mul_le_mul_of_nonneg_right u e.le⟩

theorem right_margin (a : Logic.Exit (register b) d) :
    (Logic.M (register b):ℝ)/25 ≤ (ideal (register b) .ordinary d).right := by
  let t := register b
  have v : 0 < Logic.H t * Logic.M t := mul_pos (Logic.H_pos _) (by exact_mod_cast M_pos b)
  have k : 980*(Logic.H t*Logic.M t) < 1000*Logic.J t d := by
    rcases (Logic.middle (graph b).bounds d).2 with h|h
    · have z : 0 ≤ Logic.J t d := a.2.1
      change 1000*Logic.J t d < -980*(Logic.H t*Logic.M t) at h
      omega
    exact h
  have r : 980*((Logic.H t:ℝ)*Logic.M t) < 1000*(Logic.J t d:ℝ) := by exact_mod_cast k
  change (Logic.M t:ℝ)/25 ≤ Reading.fraction (Logic.J t d) (20*Logic.H t)
  rw [Reading.fraction,Int.cast_mul,Int.cast_ofNat]
  have p : 0 < (Logic.H t:ℝ) := by exact_mod_cast Logic.H_pos t
  rw [le_div_iff₀ (by positivity)]
  linarith only [r,mul_pos p (show 0 < (Logic.M t:ℝ) from M_pos b)]

private theorem product {k x L : ℝ} (p : 0 < L) (e : L / 25 ≤ k*x)
    (m : -2 < k) (n : k < 0) : x < -L/60 := by
  by_contra! f
  linarith only [p,e,mul_le_mul_of_nonpos_left f n.le,
    mul_le_mul_of_nonneg_right m.le p.le]

variable {x : Sample} {s : Fin (dim x) → Time}
theorem signs {y : Bits x.input} {f : Fine z (allowance z)}
    (lim : z ≤ Forge.limit) (e : x.seed = Forge.output z x.input) (big : 2000000000 ≤ allowance z)
    (v : Working x s) (a : Work f x s) (t : Pass.Upper x f s)
    (k : -2 < gain x.input (body x) s x.axes)
    (u : Logic.Exit (register x.input) y)
    (eq : remaining (v:=x.input) s = fractions x.input y) :
    Contact.signedA x s 22 < -(eps (τ z x.input))/60 ∧
    Contact.signedA x s 23 < -(Angular.Sense.mark z x.input)/100 ∧
    Local.shade x truth s 4 < -(eps (τ z x.input))/10 ∧
    -0.60 * Angular.Sense.mark z x.input < Local.height x truth s 4 := by
  have sig := generated_signal f.pos f.limit e
  have tr : Triangle (panel z x.input) := Reference.triangle_ok _
  have l := a.left_read big sig eq v.open_gate
  have r := a.right_read big sig eq v.open_gate
  rw [floorL,ordinary_left z x.input tr] at l
  rw [floorR,ordinary_right z x.input tr] at r
  have q := t.upper lim
    big sig v.open_gate
  rw [eq] at q
  have j := q.decoded tr
  have h := j.band (graph x.input).bounds (Reading.work_range (graph x.input).bounds (Logic.exit_ordinary u))
  have y₁ := (Reading.large (graph x.input).bounds (p:=.ordinary) (Logic.exit_ordinary u)).1
  have y₂ := (Reading.large (graph x.input).bounds (p:=.exit) u).2.2
  rw [Reading.exit_top] at y₂
  obtain ⟨p,b,_⟩ := budget f.pos x.input
  have m := f.tight x.input
  change |gapAt x s 22 - eps (τ z x.input)*_| ≤ _ at l
  change |gapAt x s 23 - eps (τ z x.input)*_| ≤ _ at r
  refine ⟨product (k:=gain x.input (body x) s x.axes) p ?_ k a.negative,?_,?_,?_⟩
  · change _ ≤ gapAt x s 22
    linarith only [m,abs_le.mp l,mul_le_mul_of_nonneg_left y₁ p.le,p]
  · have w : Angular.Sense.mark z x.input / 30 ≤ gapAt x s 23 := by
      unfold Angular.Sense.mark at b ⊢
      linarith only [m,abs_le.mp r,mul_le_mul_of_nonneg_left (right_margin u) p.le,p,b]
    change gain x.input (body x) s x.axes * Contact.signedA x s 23 ≥ _ at w
    by_contra! d
    have mp := p.trans_le b
    linarith only [mp,w,mul_le_mul_of_nonpos_left d a.negative.le,
      mul_le_mul_of_nonneg_right k.le mp.le]
  · rw [Local.shade,Trend.same_g truth (Trial.base z x.input)]
    have kd := (rates f.pos x.input).kd_lo
    have ce := mul_le_mul_of_nonneg_left y₂ p.le
    have u := mul_le_mul_of_nonneg_left ce (show 0 ≤ (rates f.pos x.input).kd by linarith only [kd])
    have d := j.direct
    change |Trial.edge _ _ - _ * (eps (τ z x.input) * _)| ≤ eps (τ z x.input)/1000 at d
    linarith only [p,u,abs_le.mp d,mul_le_mul_of_nonneg_right kd p.le]
  rw [Local.height,Trend.same_q truth (Trial.base z x.input)]
  unfold Angular.Sense.mark
  rw [←mul_assoc]
  exact h.1
end Release
end
end Bloom.Plan.MeshCert.Accuracy

import Blooming.EmitPlaneDisplacement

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
open Swivel (pole)
open Cert.Ref.Tangent (tip D4 normal Y L m)
open Angular.Sense.Local (W A)
open Compact.Emit (register)
open Angular.Sense (mark)
open Scale (eps nu)

variable {z : ℚ} {b : Compact.Emit.Fixed} {r : ℝ}

theorem small_angle (h : Fine z r) {u a d A : ℝ} (l : 0 ≤ u) (m : u ≤ travel z b)
    (i : |a-A| ≤ r*nu (cap b) (τ z b)) (j : |d| + |A| ≤ r) :
    |delta u a d - 2*u*A| ≤ 4 * fault z b r := by
  have p : 0 ≤ r := zero_le_one.trans h.large
  have v := mul_le_mul_of_nonneg_left (m.trans (h.travel_nu b)) p
  have e : u ≤ 1 := by linarith only [m,h.travel_lt b,
    le_mul_of_one_le_left (h.travel_pos b).le h.large]
  have w : |d - u*A| ≤ r := (abs_sub _ _).trans (by
    rw [abs_mul,abs_of_nonneg l]
    exact (add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) e) _).trans j)
  have n : 0 ≤ r*nu (cap b) (τ z b) := (abs_nonneg _).trans i
  have k : travel z b * (r * nu (cap b) (τ z b)) ≤ fault z b r := by
    rw [←mul_assoc,mul_comm (travel z b)]
    exact h.product b
  have f : 0 ≤ fault z b r := (mul_nonneg (h.travel_pos b).le n).trans k
  have q : |u*(d-u*A)| ≤ r*nu (cap b) (τ z b) := by
    rw [abs_mul,abs_of_nonneg l]
    exact (mul_le_mul_of_nonneg_left w l).trans ((mul_comm _ _).le.trans v)
  have x := (mul_le_mul_of_nonneg_left i l).trans ((mul_le_mul_of_nonneg_right m n).trans k)
  have y := (mul_le_mul_of_nonneg_left q l).trans ((mul_le_mul_of_nonneg_right m n).trans k)
  rw [abs_le]
  unfold delta
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    linarith only [x,y,mul_le_mul_of_nonneg_left (neg_le_abs (a-A)) l,
      mul_le_mul_of_nonneg_left (neg_le_abs (u*(d-u*A))) l,mul_nonneg f (sq_nonneg u)]
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [x,y,mul_le_mul_of_nonneg_left (le_abs_self (a-A)) l,
    mul_le_mul_of_nonneg_left (le_abs_self (u*(d-u*A))) l,mul_nonneg f (sq_nonneg u)]

theorem control (g : Trend ℱ c X truth) {f j : α → ℝ} {a d : ℝ}
    (p : Near ℱ (shift X) f (fun _ => a) a)
    (q : Near ℱ (shift X) j (fun _ => d) d) :
    ∀ᶠ i in ℱ, ∀ u, 0 ≤ u → u ≤ travel (c i) (X i).input →
      |delta u (f i) (j i) - 2*u*a| ≤ 4*fault (c i) (X i).input (allowance (c i)) := by
  filter_upwards [g.fine,aspect_error g p zero_lt_one,
    q.left.abs.eventually (ge_mem_nhds (lt_add_one |d|)),
    g.allow.eventually (eventually_ge_atTop (|d|+1+|a|))] with i h l e t u hu hm
  rw [div_one] at l
  exact small_angle h hu hm l ((add_le_add_left e _).trans t)
end Release
end
end Bloom.Plan.MeshCert.Accuracy

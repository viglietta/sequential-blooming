import Blooming.AngularSmallSenseSnap
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern
variable {m : Nat} {A : Type} {t : Test m A} {b : State m A}
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
variable {v : Fixed} {c : ℚ} {p : Probe}
open Scale
variable {L B s z : ℝ}
open Spatial PhysicalLock
variable {h : Fine c L} {n : Nat} {d : Solid n} {x : Pose n} {i : Fin n}
  {mode : Reading.Phase} {q g : ℝ} {w : Bits v}

theorem Fine.cube (h : Fine c L) (v : Fixed) :
    L^3 * kappa (τ c v) ≤ 1 ∧ L * kappa (τ c v) ≤ 1 := by
  have p := (h.tiny v).pos
  have z : 0 ≤ L := by linarith only [h.large]
  have u : L * τ c v ≤ 1 :=
    (mul_le_mul_of_nonneg_left (h.tiny v).tiny z).trans (h.bound.trans (by norm_num))
  have j := pow_le_one₀ (mul_nonneg z p.le) u (n:=3)
  rw [mul_pow] at j
  exact ⟨j,(mul_le_mul_of_nonneg_right (le_self_pow₀ h.large (by decide : 3 ≠ 0))
    (pow_nonneg p.le 3)).trans j⟩

def instant (h : Fine c L) (v : Fixed) : Time :=
  ⟨L * kappa (τ c v),mul_nonneg (by linarith only [h.large])
    (pow_nonneg (h.tiny v).pos.le 3),(h.cube v).2⟩

theorem Fine.coarse (h : Fine c L) (v : Fixed) :
    L * (cap v * eps (τ c v)) ≤ kappa (τ c v) := by
  have a : L * (cap v * τ c v) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (h.tiny v).Bt (by linarith only [h.large])).trans
      (h.bound.trans (by norm_num))
  unfold eps kappa
  linarith only [mul_le_mul_of_nonneg_right a (pow_nonneg (h.tiny v).pos.le 3)]

def slope (L : ℝ) (f : Frame d x i) :=
  let r := Spatial.sq (d.hinge i).w
  let u := (1+r)^2
  3*u ≤ L * Frame.kick f.linear f.quadratic r 0 ∧
  |r * f.linear - f.quadratic| ≤ L*u

private theorem adequate {r a b k : ℝ} (z : 0 ≤ r) (p : 0 ≤ k) (l : 0 ≤ L)
    (u : L^3 * k ≤ 1) (e : L*k ≤ 1)
    (j : 3*(1+r)^2 ≤ L * Frame.kick a b r 0)
    (m : |r*a-b| ≤ L*(1+r)^2) :
    3*k*((1+r)*(1+(1-L*k)^2*r)) ≤ 2*(L*k)*Frame.kick a b r (L*k) := by
  have d := pow_le_one₀ (sub_nonneg.mpr e) (sub_le_self 1 (mul_nonneg l p)) (n:=2)
  have y := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d z)
    (show 0 ≤ 1+r by positivity)
  have n := mul_le_mul_of_nonneg_left (abs_le.mp m).1 (show 0 ≤ L^2*k by positivity)
  have v := mul_le_mul_of_nonneg_right u (sq_nonneg (1+r))
  have good : 2*(1+r)^2 ≤ L * Frame.kick a b r (L*k) := by
    unfold Frame.kick at *
    linarith only [v,n,j]
  linarith only [mul_le_mul_of_nonneg_left y p,mul_le_mul_of_nonneg_left good p,
    mul_nonneg p (sq_nonneg (1+r))]

theorem slope.turn (h : Fine c L) (v : Fixed) {f : Frame d x i} (a : slope L f) :
    f.Adequate (instant h v) (τ c v) :=
  adequate (Spatial.nonneg _) (pow_nonneg (h.tiny v).pos.le 3)
    (by linarith only [h.large]) (h.cube v).1 (h.cube v).2 a.1 a.2

end
end Bloom.Angular.Sense

import Blooming.AngularSmallSenseScan
namespace Bloom.Angular.Sense
noncomputable section
open Logic Pattern Spatial PhysicalLock Spatial.Panel Scale
open Plan.EmitPlane Plan.EmitPlane.Instrument Compact.Emit
open Plan.MeshCert (Sample)
namespace Local
variable {X : Sample} {c : ℚ} {L : ℝ}

open Set
variable {p : PhysicalTest.Point} {x : Pose (dim X)} {i : Fin (dim X)}
  {h : Fine c L} {q g : ℝ → ℝ} {v : Fixed} {H speed : ℝ}

theorem arc_upper (u : Arc h v q g H speed) (a : u.a ≤ 2000) (b : u.b ≤ L)
    {w : ℝ} (k : w ∈ Icc (0:ℝ) 1) : q w ≤ 2001 * travel c v := by
  obtain ⟨p,t⟩ := u.bounds _ k
  have l : L * u.u w ≤ 1/1000000 :=
    (mul_le_mul_of_nonneg_left t (by linarith only [h.large])).trans (h.travel_lt v)
  have e : u.a + u.u w * u.b ≤ 2001 := by
    linarith only [mul_le_mul_of_nonneg_left b p,a,l]
  rw [u.first w k,div_le_iff₀ (by positivity),numerator]
  linarith only [mul_le_mul_of_nonneg_left e p,t,mul_nonneg (h.travel_pos v).le (sq_nonneg (u.u w))]

theorem arc_lower (u : Arc h v q g H speed) (a : 0 ≤ speed)
    {w : ℝ} (k : w ∈ Icc (0:ℝ) 1) : 0 ≤ q w := by
  obtain ⟨p,t⟩ := u.bounds _ k
  have l : L * u.u w ≤ 1/1000000 :=
    (mul_le_mul_of_nonneg_left t (by linarith only [h.large])).trans (h.travel_lt v)
  have e : 0 ≤ u.a + u.u w * u.b := by
    linarith only [mul_le_mul_of_nonneg_left u.moderate p,a,u.fast,l]
  rw [u.first w k,numerator]
  exact div_nonneg (mul_nonneg p e) (by positivity)

theorem arc_start (u : Arc h v (fun t => q 1 - q (1-t)) g H speed)
    (a : u.a ≤ 2000) (b : u.b ≤ L) (n : |q 1| ≤ travel c v) :
    ∀ w ∈ Icc (0:ℝ) 1, -q w ≤ sizeError c v L := by
  intro w k
  have r := arc_upper u a b (w:=1-w) ⟨sub_nonneg.mpr k.2,sub_le_self _ k.1⟩
  rw [sub_sub_cancel] at r
  unfold sizeError
  linarith only [abs_le.mp n,r,h.unit v]

theorem arc_exit (u : Arc h v (fun t => q t - q 0) g H speed)
    (a : 0 ≤ speed) (n : |q 0| ≤ travel c v) :
    ∀ w ∈ Icc (0:ℝ) 1, -q w ≤ sizeError c v L := by
  intro w k
  unfold sizeError
  linarith only [abs_le.mp n,arc_lower u a k,h.unit v]

end Local
end
end Bloom.Angular.Sense

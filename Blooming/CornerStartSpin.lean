import Blooming.CornerLegacy
import Blooming.StartRoute

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Pattern Target Filter Topology
open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (Axes Window)
open Realize (mag_nn mag_add mag_sub)
open Spatial.Branch (drift finish)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample}

namespace Start

theorem cauchy (u y : V) : |dot u y| ≤ mag u * mag y := by
  have l : (dot u y)^2 + Spatial.sq (cross u y) = Spatial.sq u * Spatial.sq y := by
    simp only [Spatial.sq,dot,cross];ring
  rw [←mag_sq u,←mag_sq y,←mul_pow] at l
  rw [abs_le]
  constructor <;> nlinarith only [l,nonneg (cross u y),mul_nonneg (mag_nn u) (mag_nn y)]

theorem dot_bound {a b : V} {x y : ℝ} (h : mag a ≤ x) (g : mag b ≤ y) :
    |dot a b| ≤ x*y :=
  (cauchy a b).trans (mul_le_mul h g (mag_nn _) ((mag_nn _).trans h))

theorem spin {a b S d u h m : ℝ} (aa : 1/2 ≤ a ∧ a ≤ 2)
    (bb : |b| ≤ 1/100) (ss : 0 ≤ S ∧ S ≤ 2) (dd : 0 ≤ d ∧ d ≤ 2)
    (uu : 0 < u) (hh : -u ≤ h ∧ h ≤ u/10) (mm : 1/2 ≤ m) :
    0 < a*u - b*h ∧ 0 < 2*m*(a*u-b*h) - d*a*h - S*b*u := by
  have bh : |b*h| ≤ (1/100)*u := by
    rw [abs_mul]
    exact mul_le_mul bb (abs_le.mpr ⟨hh.1,by linarith only [uu,hh]⟩)
      (abs_nonneg _) (by norm_num)
  have l : 49/100*u ≤ a*u-b*h := by
    linarith only [(abs_le.mp bh).2,mul_le_mul_of_nonneg_right aa.1 uu.le]
  have p : 0 < a*u-b*h := by linarith only [l,uu]
  have dh : d*a*h ≤ 4*(u/10) :=
    (mul_le_mul_of_nonneg_left hh.2
      (mul_nonneg dd.1 (by linarith only [aa] : 0 ≤ a))).trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul dd.2 aa.2 (by linarith only [aa]) (by norm_num)).trans
        (by norm_num)) (by positivity))
  have sb : S*b ≤ 2*(1/100) :=
    (mul_le_mul_of_nonneg_left (abs_le.mp bb).2 ss.1).trans
      (mul_le_mul_of_nonneg_right ss.2 (by norm_num))
  exact ⟨p,by linarith only [uu,l,dh,mul_le_mul_of_nonneg_right sb uu.le,
    mul_le_mul_of_nonneg_right mm p.le]⟩

theorem transport {s v n x : V} {t : ℝ} (ortho : dot s v = 0)
    (ha : 1/2 ≤ dot n s ∧ dot n s ≤ 2) (hb : |dot n v| ≤ 1/100)
    (ss : Spatial.sq s ≤ 2) (vv : Spatial.sq v ≤ 2) (gain : 0 < dot v x)
    (band : -dot v x ≤ dot s x ∧ dot s x ≤ dot v x/10)
    (acute : 1/2 ≤ dot s (t • s-v)) :
    0 < dot (drift n (cross s (t • s - v))) x ∧
    0 < dot (finish n s (t • s-v)) x := by
  have r (a : V) : cross a (cross s (t • s-v)) = dot a s • v - dot a v • s := by
    rw [cross_twice,dot_minus,dot_right,sub_smul,smul_sub,smul_smul,
      mul_comm t,sub_sub_sub_cancel_left]
  let B := dot n s • v - dot n v • s
  have q : dot B s = -dot n v * Spatial.sq s := by
    rw [dot_swap]
    unfold B
    rw [dot_minus,dot_right,dot_right,ortho,Spatial.sq]
    ring
  have p : dot B v = dot n s * Spatial.sq v := by
    rw [dot_swap]
    unfold B
    rw [dot_minus,dot_right,dot_right,dot_swap v s,ortho,Spatial.sq,mul_zero,sub_zero]
  have d : dot B x = dot n s*dot v x - dot n v*dot s x := by
    rw [dot_swap]
    unfold B
    rw [dot_minus,dot_right,dot_right,dot_swap x v,dot_swap x s]
  obtain ⟨i,j⟩ := spin ha hb ⟨nonneg s,ss⟩ ⟨nonneg v,vv⟩ gain band acute
  simp only [finish,drift,r n]
  refine ⟨by rw [d];exact i,?_⟩
  change 0 < dot ((2*dot s (t • s-v)) • B + cross B (cross s (t • s-v))) x
  rw [r,q,p,dot_swap,dot_plus,dot_right,dot_swap x B,d,dot_minus x,dot_right x,dot_right x,
    dot_swap x s,dot_swap x v]
  linarith only [j]

end Start
end
end Bloom.Plan.MeshCert

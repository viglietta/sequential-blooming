import Blooming.MeshCertLimit

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Trace (Flag)
open Filter Topology
open Angular.Fan (Axes)
open Cert.Ref (bounds)
open Cert.Ref.Panel (relative U pt eval)
open Realize (prototype arm i₀ members tend_dot tend_cross)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}

theorem solve3 {a b c p : V} (h : dot a (cross b c) ≠ 0) :
    (dot a (cross b c))⁻¹ • (dot a p • cross b c + dot b p • cross c a +
      dot c p • cross a b) = p := by
  have m : dot a p • cross b c + dot b p • cross c a +
      dot c p • cross a b = dot a (cross b c) • p := by
    ext <;> simp only [cross,dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring
  rw [m,inv_smul_smul₀ h]

theorem tend_rows {A B C X : α → V} {a b c x : V} (h : dot a (cross b c) ≠ 0)
    (pa : Tendsto A ℱ (𝓝 a)) (pb : Tendsto B ℱ (𝓝 b)) (pc : Tendsto C ℱ (𝓝 c))
    (xa : Tendsto (fun i => dot (A i) (X i)) ℱ (𝓝 (dot a x)))
    (xb : Tendsto (fun i => dot (B i) (X i)) ℱ (𝓝 (dot b x)))
    (xc : Tendsto (fun i => dot (C i) (X i)) ℱ (𝓝 (dot c x))) :
    Tendsto X ℱ (𝓝 x) := by
  have s := tend_dot pa (tend_cross pb pc)
  have u := (s.inv₀ h).smul (((xa.smul (tend_cross pb pc)).add
    (xb.smul (tend_cross pc pa))).add (xc.smul (tend_cross pa pb)))
  rw [solve3 h] at u
  apply u.congr'
  filter_upwards [s.eventually (isOpen_ne.mem_nhds h)] with i p
  exact solve3 p

theorem squeeze {x y : α → ℝ} {d : ℝ} (l : Tendsto y ℱ (𝓝 0))
    (h : ∀ᶠ i in ℱ, |x i-d| ≤ y i) :
    Tendsto x ℱ (𝓝 d) := by
  have a := l.const_sub d
  have b := l.const_add d
  rw [sub_zero] at a
  rw [add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
  · filter_upwards [h] with i m
    change d-y i ≤ x i
    linarith only [abs_le.mp m]
  · filter_upwards [h] with i m
    change x i ≤ d+y i
    linarith only [abs_le.mp m]

end
end Bloom.Plan.MeshCert

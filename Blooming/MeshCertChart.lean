import Blooming.MeshCertLabels
import Blooming.AngularSmallStrip

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Angular.Fan (Axes)
open Mesh.Frame (Plane)

variable (A : Axes)
def chart (y : V) : Point := ⟨dot A.R y,dot A.D y,dot A.S y⟩
def det := dot A.R (cross A.D A.S)
def lift (x : Point) := (det A)⁻¹ • (x.r • cross A.D A.S +
  x.d • cross A.S A.R + x.h • cross A.R A.D)

theorem fromChart (ind : det A ≠ 0) (x : Point) : chart A (lift A x) = x := by
  have r : dot A.R (x.r • cross A.D A.S + x.d • cross A.S A.R + x.h • cross A.R A.D)
      = det A * x.r := by simp [dot,cross,det];ring
  have d : dot A.D (x.r • cross A.D A.S + x.d • cross A.S A.R + x.h • cross A.R A.D)
      = det A * x.d := by simp [dot,cross,det];ring
  have h : dot A.S (x.r • cross A.D A.S + x.d • cross A.S A.R + x.h • cross A.R A.D)
      = det A * x.h := by simp [dot,cross,det];ring
  simp only [chart,lift,dot_right,r,d,h,inv_mul_cancel_left₀ ind]

def Scaled (x y : ℝ) := ∃ l : ℝ, 0 < l ∧ x = l*y

theorem Scaled.transfer {x y : ℝ} (e : Scaled x y) :
    (0 ≤ x ↔ 0 ≤ y) ∧ (x = 0 ↔ y = 0) ∧ (0 < x ↔ 0 < y) := by
  obtain ⟨l,h,rfl⟩ := e
  exact ⟨mul_nonneg_iff_of_pos_left h,by simp [h.ne'],mul_pos_iff_of_pos_left h⟩

def Local (p : Planes n) (f : Frame n) (a κ : ℝ) :=
  ∀ g : Plane n, ∀ y, Scaled (gap p (name g) y) (f.slack a κ (chart A y) g)

def Outer (u : Face n) := ∀ g : Plane n, name g ≠ u

def Fresh (p : Planes n) :=
  ∀ u, Outer u → u ≠ I →
  ∀ r ∈ [788,831], ∀ d ∈ [0,8], ∀ h ∈ [-(9/4096),0],
    0 < gap p u (lift A ⟨r,d,h⟩)

def Seam (p : Planes n) :=
  ∃ k t : ℝ, 0 < k ∧ 0 ≤ t ∧ ∀ y, Scaled (gap p I y)
    ((chart A y).d - t*(chart A y).h + k*((chart A y).r-750))

end
end Bloom.Plan.MeshCert

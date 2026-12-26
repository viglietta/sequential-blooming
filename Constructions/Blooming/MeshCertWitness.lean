import Blooming.RawSolidDeterminants
import Blooming.MeshEdges

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

def gap (p : Planes n) (u : Face n) (y : V) :=
  (p.offset u : ℝ) - dot (real (p.normal u)) y

def Fits (p : Planes n) (x : Triple n) (y : V) :=
  ∀ u, 0 ≤ gap p u y ∧ (gap p u y = 0 ↔ u ∈ corners x)

def ExistsAt (p : Planes n) (x : Triple n) := ∃ y, Fits p x y

theorem Fits.tight {x : Triple n} {y : V} (g : Fits p x y) {u : Face n}
    (e : u ∈ corners x) : dot (real (p.normal u)) y = (p.offset u : ℝ) :=
  (sub_eq_zero.mp ((g u).2.mpr e)).symm

theorem Fits.loose {x : Triple n} {y : V} (g : Fits p x y) {u : Face n}
    (e : u ∉ corners x) : 0 < gap p u y :=
  (g u).1.lt_of_ne (fun h => e ((g u).2.mp h.symm))

theorem independent (pos : 0 < n) (all : ∀ x ∈ vertices n, ExistsAt p x)
    {x : Triple n} (hx : x ∈ vertices n) : p.minor x ≠ 0 := by
  obtain ⟨t,ht⟩ := all x hx
  let v := fun u => real (p.normal u)
  have along {i j k : Face n} (hi : i ∈ corners x) (hj : j ∈ corners x)
      (hk : k ∈ corners x) (nj : j ≠ i) (nk : k ≠ i) :
      ∃ y : V, dot (v i) y < 0 ∧ dot (v j) y = 0 ∧ dot (v k) y = 0 := by
    obtain ⟨z,hz,b,s⟩ := corner_next pos hx hi
    obtain ⟨r,g⟩ := all z hz
    refine ⟨r-t,?_⟩
    simp only [v,Solid.dot_diff,ht.tight hi,ht.tight hj,ht.tight hk,
      g.tight (s j hj nj),g.tight (s k hk nk),sub_self]
    exact ⟨sub_neg.mpr (sub_pos.mp (g.loose b)),trivial,trivial⟩
  have l := Pattern.simple hx pos
  simp only [corners,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at l
  have i : x.1 ∈ corners x := by simp [corners]
  have j : x.2.1 ∈ corners x := by simp [corners]
  have k : x.2.2 ∈ corners x := by simp [corners]
  obtain ⟨u,a,b,c⟩ := along i j k (Ne.symm l.1.1) (Ne.symm l.1.2)
  obtain ⟨w,d,e,h⟩ := along j i k l.1.1 (Ne.symm l.2.1)
  obtain ⟨z,r,s,q⟩ := along k i j l.1.2 l.2.1
  have B : Spatial.Corner.Basis (v x.1) (v x.2.1) (v x.2.2) u w z :=
    ⟨a,d,r,e,s,b,q,c,h⟩
  intro eq
  exact B.full (by rw [← p.cast_minor x,eq,Rat.cast_zero])

private theorem cramer (u x y z t : V) :
    dot u (dot x t • cross y z + dot y t • cross z x + dot z t • cross x y) =
      dot x (cross y z) * dot u t := by
  have h : dot x t • cross y z + dot y t • cross z x + dot z t • cross x y =
      dot x (cross y z) • t := by ext <;> simp [cross,dot] <;> ring
  rw [h,dot_right]

theorem Fits.minor {x : Triple n} {y : V} (g : Fits p x y) (u : Face n) :
    (p.test x u : ℝ) = (p.minor x : ℝ)^2 * gap p u y := by
  have a : (Raw.qdot (p.normal u) (p.numerator x) : ℝ) =
      (p.minor x : ℝ) * dot (real (p.normal u)) y := by
    have num : real (p.numerator x) =
        (p.offset x.1 : ℝ) • cross (real (p.normal x.2.1)) (real (p.normal x.2.2)) +
        (p.offset x.2.1 : ℝ) • cross (real (p.normal x.2.2)) (real (p.normal x.1)) +
        (p.offset x.2.2 : ℝ) • cross (real (p.normal x.1)) (real (p.normal x.2.1)) := by
      ext <;> simp [real,Planes.numerator,Planes.wedge,cross]
    rw [Raw.cast_dot,num,←g.tight (u:=x.1) (by simp [corners]),
      ←g.tight (u:=x.2.1) (by simp [corners]),←g.tight (u:=x.2.2) (by simp [corners]),
      p.cast_minor]
    exact cramer ..
  rw [p.numerator_dot,Rat.cast_sub,Rat.cast_mul] at a
  rw [Planes.test,Rat.cast_mul,gap]
  linear_combination -(p.minor x : ℝ) * a

theorem certify (pos : 0 < n) (all : ∀ x ∈ vertices n, ExistsAt p x) : p.Positive := by
  refine ⟨pos,fun x h u off => ?_⟩
  have nz : (p.minor x : ℝ) ≠ 0 := by exact_mod_cast independent pos all h
  obtain ⟨_,g⟩ := all x h
  have e : 0 < (p.test x u : ℝ) := by rw [g.minor]; exact mul_pos (sq_pos_of_ne_zero nz) (g.loose off)
  exact_mod_cast e

end
end Bloom.Plan.MeshCert

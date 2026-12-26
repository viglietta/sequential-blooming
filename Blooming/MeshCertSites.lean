import Blooming.MeshCert

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Angular.Fan (Axes)
variable {A : Axes}

theorem unique (h : p.Positive) {x : Triple n} (hx : x ∈ vertices n) {y : V}
    (tight : ∀ u ∈ corners x, gap p u y = 0) :
    h.table.atPoint x = y := by
  have nz : (p.minor x:ℝ) ≠ 0 := by exact_mod_cast h.nonzero hx
  let u := fun i => real (p.normal i)
  have q (i : Face n) (hi : i ∈ corners x) :
      dot (u i) (h.table.atPoint x - y) = 0 := by
    have g : dot (u i) (h.table.atPoint x) = (p.offset i:ℝ) := by
      rw [show dot (u i) (h.table.atPoint x) = _ from
        (Raw.cast_dot (p.raw.normal i) (p.raw.locate x)).symm,h.signs.tight x hx i hi]
      rfl
    rw [Solid.dot_diff,g]
    exact tight i hi
  have r (i j k z : V) : dot i (cross j k) • z =
      dot i z • cross j k + dot j z • cross k i + dot k z • cross i j := by
    ext <;> simp [cross,dot] <;> ring
  have w : (p.minor x:ℝ) • (h.table.atPoint x - y) = 0 := by
    rw [p.cast_minor,r]
    simp only [u] at q
    rw [q x.1 (by simp [corners]),q x.2.1 (by simp [corners]),q x.2.2 (by simp [corners])]
    simp
  exact sub_eq_zero.mp ((smul_eq_zero.mp w).resolve_left nz)

theorem New.mem (i : New n) : i.triple ∈ vertices n := by
  rcases i with ⟨j,s⟩|_
  · cases s <;> simp [triple,vertices]
  · exact core_mem n 29

theorem site (h : p.Positive) (s : f.Small a κ) (rank : det A ≠ 0) (g : Local A p f a κ)
    (i : New n) : h.table.atPoint i.triple = lift A (i.place f a κ) := by
  apply unique h i.mem
  intro u m
  obtain ⟨k,rfl⟩ := i.local_only m
  have v := g k (lift A (i.place f a κ))
  rw [fromChart _ rank] at v
  exact v.transfer.2.1.mpr ((place_ok s i k).2.mpr m)

theorem vertex26 (h : p.Positive) (rank : det A ≠ 0) (g : Local A p f a κ)
    (seam : Seam A p) :
    h.table.atPoint (core n 26) = lift A ⟨750,0,0⟩ := by
  apply unique h (core_mem n 26)
  intro u m
  have z : u ∈ [Pattern.label .C,I,Pattern.label .Q] := m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl|rfl|rfl
  · have v := g .side (lift A ⟨750,0,0⟩)
    rw [fromChart _ rank] at v
    exact v.transfer.2.1.mpr (show 0 + a * 0 = 0 by ring)
  · obtain ⟨k,t,_,_,e⟩ := seam
    have v := e (lift A ⟨750,0,0⟩)
    rw [fromChart _ rank] at v
    exact v.transfer.2.1.mpr (show (0:ℝ)-t*0 + k*(750-750) = 0 by ring)
  · have v := g (.data 0) (lift A ⟨750,0,0⟩)
    rw [fromChart _ rank] at v
    exact v.transfer.2.1.mpr (sub_self _)

theorem vertex29 (h : p.Positive) (s : f.Small a κ) (rank : det A ≠ 0)
    (g : Local A p f a κ) :
    h.table.atPoint (core n 29) =
      lift A ⟨830,f.foot a,f.height n 830 (f.foot a)⟩ :=
  site h s rank g .cap

end
end Bloom.Plan.MeshCert

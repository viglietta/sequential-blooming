import Blooming.PanelLoad
import Blooming.MeshCert
import Blooming.FaceBounds

namespace Bloom.Spatial.Panel.Strip
open Pattern Realize
noncomputable section
variable {n : Nat} {d : Solid (n+16)} {a : Strip d} {s : Fin (n+16) → Time}

def smallList : List (Fin 30) := [5,14,15,16,25,27]

theorem z_corner {v : Triple n} (h : v ∈ vertices n) (z : label .Z ∈ corners v) :
    ∃ i ∈ smallList, v = core n i := by
  have u (k : Nat) (w : k ≤ n) : label .Z ≠ F k w := by
    cases k <;> intro e <;> cases e
  rw [vertices] at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      change Fin 30 at i
      change label .Z ∈ corners (core n i) at z
      refine ⟨i,?_,rfl⟩
      fin_cases i <;> first | decide | simp [core,Pattern.fixed,corners,u,I,W,H,label] at z
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [corners,rowC,u,label,panel] at z
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp [corners,rowW,u,W,label,panel] at z

def SixSmall (T : Plan.Table d) : Prop :=
  ∀ i ∈ smallList, mag (T.atPoint (core n i)) ≤ 100

theorem mag_dot (x y : V) : dot x y ≤ mag x * mag y := by
  have h : (dot x y)^2 + sq (cross x y) = sq x * sq y := by
    simp only [sq,dot,cross];ring
  rw [←mag_sq x,←mag_sq y,←mul_pow] at h
  nlinarith only [h,nonneg (cross x y),mul_nonneg (mag_nn x) (mag_nn y)]

theorem SixSmall.near {T : Plan.Table d} (b : SixSmall T) : Near d := by
  have m := T.meets (core_mem n 27)
  have t := T.meets (core_mem n 5)
  refine ⟨⟨_,(m (label .Q)).mpr (by simp [core,Pattern.fixed,corners]),
    (m I).mpr (by simp [core,Pattern.fixed,corners]),b 27 (by decide)⟩,
    ⟨_,(t (label .Z)).mpr (by simp [core,Pattern.fixed,corners]),
    (t H).mpr (by simp [core,Pattern.fixed,corners]),b 5 (by decide)⟩,?_⟩
  intro x hx
  have u : dot x x ≤ mag x * 100 := by
    apply Corner.face_upper T.all_forms (fun y hy => (T.vertices_valid y hy).1) _ hx
    intro y hy e
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,g,rfl⟩ := z_corner hv ((T.meets hv (label .Z)).mp e)
    exact (mag_dot _ _).trans (mul_le_mul_of_nonneg_left (b i g) (mag_nn x))
  change sq x ≤ _ at u
  rw [← mag_sq] at u
  nlinarith

end
end Bloom.Spatial.Panel.Strip

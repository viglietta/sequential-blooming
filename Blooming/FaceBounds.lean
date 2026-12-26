import Blooming.CornerInput
import Blooming.RawSolid

namespace Bloom.Spatial.Corner
noncomputable section
variable {n : Nat} {d : Solid n} {L : List V}

theorem penalty (u v : V → ℝ)
    (pos : ∀ p ∈ L, 0 ≤ v p) (base : ∀ p ∈ L, v p = 0 → u p ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ p ∈ L, u p ≤ t * v p := by
  induction L with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨t,ht,b⟩ := ih (fun p h => pos p (List.mem_cons_of_mem a h))
      (fun p h => base p (List.mem_cons_of_mem a h))
    refine ⟨max t (u a / v a),ht.trans (le_max_left ..),fun p hp => ?_⟩
    have hv := pos p hp
    rcases List.mem_cons.mp hp with rfl|h
    · rcases hv.eq_or_lt with e|e
      · exact (base p hp e.symm).trans
          (mul_nonneg (ht.trans (le_max_left ..)) hv)
      exact (div_le_iff₀ e).mp (le_max_right ..)
    exact (b p h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hv)

theorem face_upper (all : Covers d L) (valid : ∀ x ∈ L, d.contains x)
    {f : Fin (n+1)} {a : V} {c : ℝ}
    (each : ∀ x ∈ L, d.onFace f x → dot a x ≤ c) {x : V} (hx : d.onFace f x) :
    dot a x ≤ c := by
  obtain ⟨t,_,b⟩ := penalty (L:=L) (fun y => dot a y - c)
    (fun y => d.offset f - dot (d.plane f) y)
    (fun y hy => sub_nonneg.mpr (valid _ hy f))
    (fun y hy h => sub_nonpos.mpr (each y hy ⟨valid _ hy,(sub_eq_zero.mp h).symm⟩))
  obtain ⟨y,hy,ub⟩ := all (a+t • d.plane f)
  have lin (p) : dot (a+t • d.plane f) p = dot a p + t*dot (d.plane f) p := by
    simp [dot];ring
  have h := ub x hx.1
  rw [lin,lin,hx.2] at h
  have g : dot a y - c ≤ t*(d.offset f - dot (d.plane f) y) := b y hy
  linarith only [g,h]

end
end Bloom.Spatial.Corner

namespace Bloom.Plan.Raw.Signs
noncomputable section
open Spatial Pattern Target
variable {n : Nat} {r : Raw n} (s : r.Signs)

theorem on_face (f : Face n) {a : V} {c : ℝ}
    (each : ∀ x ∈ vertices n, f ∈ corners x → dot a (real (r.locate x)) ≤ c)
    {p : V} (h : s.body.onFace (number f) p) : dot a p ≤ c := by
  apply Corner.face_upper s.table.all_forms (fun x hx => (s.table.vertices_valid x hx).1) _ h
  intro y hy face
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact each _ hx ((s.table.meets hx _).mp face)

end
end Bloom.Plan.Raw.Signs

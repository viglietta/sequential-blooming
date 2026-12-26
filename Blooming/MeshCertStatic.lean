import Blooming.MeshCert

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Angular.Fan (Axes)
variable {A : Axes}

def names (n : Nat) : List (Face n) :=
  Pattern.H :: (List.finRange 16).map (fun i => Pattern.label (named i))

theorem in_names {u : Face n} : u ∈ names n ↔ Named u := by
  rcases u with _|(s|i)
  · exact iff_of_true (List.mem_cons_self ..) trivial
  · refine iff_of_true (List.mem_cons_of_mem _ (List.mem_map.mpr ?_)) trivial
    exact ⟨flagId s,List.mem_finRange _,by rw [named_id]⟩
  · simp [names,Named,Pattern.H,Pattern.label]

theorem names_size (n : Nat) : (names n).length = 17 := by simp [names]

private theorem spare (x : Triple n) : ∃ f, Named f ∧ f ∉ corners x := by
  by_contra! h
  let fs : List (Face n) := [Pattern.H,Pattern.label .A,Pattern.label .B,Pattern.label .C]
  have sub : fs ⊆ corners x := by
    intro f hf
    refine h f ?_
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> trivial
  have u := (show fs.Nodup by simp [fs,Pattern.H,Pattern.label]).length_le_of_subset sub
  exact (by decide : ¬4 ≤ 3) u

def test (p : Planes n) : Bool :=
  (List.finRange 29).all (fun i => (names n).all (fun u =>
    decide (u ∉ corners (old n i) → 0 < p.test (old n i) u)))

def Static (p : Planes n) :=
  ∀ i : Fin 29, ∀ u, Named u → u ∉ corners (old n i) → 0 < p.test (old n i) u

theorem test_iff : test p = true ↔ Static p := by
  simp only [test,Static,List.all_eq_true,List.mem_finRange,forall_const,
    in_names,decide_eq_true_eq]

theorem Static.fixed (st : Static p) : Fixed p := by
  intro i
  obtain ⟨f,hf,off⟩ := spare (old n i)
  have nz := left_ne_zero_of_mul ((st i f hf off).ne')
  refine ⟨real (p.point (old n i)),fun u hu => ?_⟩
  rw [gap,←Raw.cast_dot,←Rat.cast_sub]
  by_cases m : u ∈ corners (old n i)
  · have eq := p.identity nz u
    rw [Planes.test,p.vanishes m,mul_zero] at eq
    have h := (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero 2 nz)
    rw [h,Rat.cast_zero]
    exact ⟨le_rfl,iff_of_true rfl m⟩
  have h := st i u hu m
  rw [p.identity nz] at h
  have e := pos_of_mul_pos_right h (sq_nonneg _)
  have pos := (Rat.cast_pos (K:=ℝ)).mpr e
  exact ⟨pos.le,iff_of_false pos.ne' m⟩

theorem static_iff (pos : 0 < n) (s : f.Small a κ) (rank : det A ≠ 0) (g : Local A p f a κ)
    (seam : Seam A p) (outside : Fresh A p) : Static p ↔ p.Positive :=
  ⟨fun h => positive pos s rank g seam outside h.fixed,
    fun h i u _ => h.side _ (core_mem n ⟨i.val,by omega⟩) u⟩

theorem check_iff (pos : 0 < n) (s : f.Small a κ) (rank : det A ≠ 0) (g : Local A p f a κ)
    (seam : Seam A p) (outside : Fresh A p) : test p = true ↔ p.check = true :=
  test_iff.trans ((static_iff pos s rank g seam outside).trans p.check_iff.symm)

end
end Bloom.Plan.MeshCert

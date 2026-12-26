import Blooming.MeshCertLocalization

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern
open Mesh (Frame)
open Mesh.Frame (Point)
variable {n : Nat} {p : Planes n} {f : Frame n} {a κ : ℝ}

open Angular.Fan (Axes)
variable {A : Axes}

def Named : Face n → Prop
  | some (.inr _) => False
  | _ => True

def Outside : Face n → Bool
  | none => true
  | some (.inl i) => i != .Q && i != .C && i != .guard
  | some (.inr _) => false

theorem recognized {u : Face n} (e : Outside u = true) : Named u ∧ Outer u := by
  constructor
  · rcases u with _|(_|_) <;> first | exact trivial | contradiction
  intro g
  rintro rfl
  cases g with
  | side => contradiction
  | endPlane => contradiction
  | data j =>
    simp only [name,F] at e
    split at e <;> contradiction

theorem exposed (i : Fin 29) : ∃ u ∈ corners (old n i), Named u ∧ Outer u := by
  have e : (corners (old n i)).any Outside = true := by fin_cases i <;> rfl
  obtain ⟨u,m,s⟩ := List.any_eq_true.mp e
  exact ⟨u,m,recognized s⟩

def Fixed (p : Planes n) :=
  ∀ i : Fin 29, ∃ y, ∀ u : Face n, Named u →
    0 ≤ gap p u y ∧ (gap p u y = 0 ↔ u ∈ corners (old n i))

theorem retained (s : f.Small a κ) (rank : det A ≠ 0) (g : Local A p f a κ)
    (seam : Seam A p) (outside : Fresh A p) (kept : Fixed p) (i : Fin 29) :
    ExistsAt p (old n i) := by
  obtain ⟨y,b⟩ := kept i
  obtain ⟨u,m,h,z⟩ := exposed (n:=n) i
  have strict := ban s rank g seam outside (y:=y) (b (Pattern.label .C) trivial).1
    (b (Pattern.label .Q) trivial).1 (b W trivial).1 z ((b u h).2.mpr m)
  refine ⟨y,fun w => ?_⟩
  rcases w with _|(k|j)
  · exact b _ trivial
  · exact b _ trivial
  · exact ⟨(strict j).le,iff_of_false (strict j).ne' (old_fixed i j)⟩

theorem positive (pos : 0 < n) (s : f.Small a κ) (rank : det A ≠ 0) (g : Local A p f a κ)
    (seam : Seam A p) (outside : Fresh A p) (kept : Fixed p) : p.Positive := by
  refine certify pos ?_
  intro x hx
  rcases divide hx with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact retained s rank g seam outside kept i
  · exact moving s rank g seam outside i

end
end Bloom.Plan.MeshCert

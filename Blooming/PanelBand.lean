import Blooming.PanelOuter
import Blooming.CornerBoxSeedResult

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Spatial.Panel.Strip Pattern
open Angular.Fan (Axes)
open Trace (Flag)
open Filter Topology
open Realize (members)
open Cert.Ref (bounds)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point} {X : α → Sample}
theorem Sample.row (x : Sample) (i : Fin x.specimen.n) (t : Bool) :
    ∃ y, Band y ∧ x.specimen.table.atPoint (if t then rowC i else rowW i) = lift x.axes y := by
  refine ⟨_,band x.profile.small (.strip i t),?_⟩
  have u := site x.valid x.profile.small x.profile.window.sound.det x.profile.localCert (.strip i t)
  cases t <;> exact u

private theorem span {l u t b c k : ℝ} (n : l ≤ t) (m : t ≤ u)
    (p : ∀ z ∈ [l,u], z*b+c ≤ k) : t*b+c ≤ k := by
  rcases le_total b 0 with g|g
  · exact (add_le_add (mul_le_mul_of_nonpos_right n g) le_rfl).trans (p l (by simp))
  exact (add_le_add (mul_le_mul_of_nonneg_right m g) le_rfl).trans (p u (by simp))

theorem over_band (A : Axes) (w : V) (k : ℝ)
    (c : ∀ r ∈ [788,831], ∀ d ∈ [0,8], ∀ h ∈ [-(9/4096),0],
      dot w (lift A ⟨r,d,h⟩) ≤ k)
    {y : Mesh.Frame.Point} (m : Band y) : dot w (lift A y) ≤ k := by
  obtain ⟨a,b,f,g,q,l⟩ := m
  let u := (det A)⁻¹ * dot w (cross A.D A.S)
  let v := (det A)⁻¹ * dot w (cross A.S A.R)
  let z := (det A)⁻¹ * dot w (cross A.R A.D)
  have e (x : Mesh.Frame.Point) : dot w (lift A x) = x.r*u + (x.d*v+x.h*z) := by
    simp only [lift,dot_right,dot_plus,u,v,z]; ring
  rw [e]
  apply span a b
  intro r hr
  rw [←add_assoc,add_comm (r*u),add_assoc]
  apply span f g
  intro d hd
  rw [←add_assoc,add_comm]
  apply span q l
  intro h hh
  have t := c r hr d hd h hh
  rw [e] at t
  exact le_trans (le_of_eq (by dsimp;ring)) t

theorem over_rows (x : Sample) (s : Fin (x.specimen.n+16) → Time)
    (f : Fin (x.specimen.n+17)) (w : V) (k : ℝ)
    (c : ∀ r ∈ [788,831], ∀ d ∈ [0,8], ∀ h ∈ [-(9/4096),0],
      dot w (Panel.place x.specimen.body s f (lift x.axes ⟨r,d,h⟩)) ≤ k)
    {i : Fin x.specimen.n} {t : Triple x.specimen.n} (m : t = rowC i ∨ t = rowW i) :
    dot w (Panel.place x.specimen.body s f (x.specimen.table.atPoint t)) ≤ k := by
  obtain ⟨a,b,u⟩ := affine_path x.specimen.body s (x.specimen.body.tree.path f) w
  obtain ⟨g,e⟩ : ∃ g : Bool, t = if g then rowC i else rowW i := by
    rcases m with r|r
    · exact ⟨true,r⟩
    exact ⟨false,r⟩
  obtain ⟨y,m,r⟩ := x.row i g
  simp only [Panel.place,u,←le_sub_iff_add_le] at c ⊢
  rw [e,r]
  exact over_band _ _ _ c m

end
end Bloom.Plan.MeshCert

import Blooming.RealizeFanTravel

namespace Bloom.Realize
noncomputable section
open Trace (Flag Settings)
open Spatial Filter Topology
open Cert.Ref
open Cert.Ref.Panel (delta relative pt eval W)
open PhysicalTest (Point tower)
variable {α : Type} {ℱ : Filter α} {F : α → Data} {v : Point}

def Meets (v : Point) (k : Fin 5) (z : Flag → ℝ) :=
  Reaches v k (z .V) (z .Q) ∧
  (∀ l ∈ spinePrefix, l ≠ .R → z l = refTime v (tower k).setting (oldFace l)) ∧
  (∀ l ∈ route (tower k).src, l ≠ .R → z l = refTime v (tower k).setting (oldFace l))

theorem frame (k : Fin 5) : tag (tower k).src ≠ branch k ∧
    RouteOK (tower k).src ∧ valid (tower k).src (tower k).j ∧ valid (tower k).src (tower k).i := by
  fin_cases k <;> decide

def patchRow (v : Point) (k : Fin 5) :=
  centered (pt v O) (Cert.Expr.row Cert.realRoot v (splitPose k))

theorem targets_patch (v : Point) (k : Fin 5) :
    PhysicalTest.vertices (patchRow v k) =
      (patchIds k).map (fun j => shift (pt v O)
        (Cert.Expr.point Cert.realRoot v (cornerAt k j))) := by
  simp only [patchRow,PhysicalTest.vertices,centered,PhysicalTest.replace,
    Cert.Expr.row,splitPose,patchIds,List.map_cons,List.map_nil]

theorem Fan.blocks (h : Fan ℱ F v) (box : Cert.Brackets bounds v) {z : Flag → ℝ} {k : Fin 5}
    (a : Meets v k z) : ∀ᶠ u in ℱ, Block (F u) z := by
  obtain ⟨ne,rv,hx,hy⟩ := frame k
  have b : (patchRow v k).Transverse := centered_positive _ (cut box k)
  apply block ne b
  · exact h.fixed.site rv a.2.2 hx
  · exact h.fixed.site rv a.2.2 hy
  · intro p m
    rw [targets_patch] at m
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp m
    exact h.site box a.1 a.2.1 jm

end
end Bloom.Realize

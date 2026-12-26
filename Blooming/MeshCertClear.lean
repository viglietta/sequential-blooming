import Blooming.MeshCertBump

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

def atMark (v : PhysicalTest.Point) (r d h : ℝ) :=
  r • arm v + d • cross (U v .c) (arm v) + h • U v .c

theorem sound (box : Cert.Brackets bounds v) {j : Option Flag} (hj : j ∈ outerList)
    {r d h : ℝ} (hr : r ∈ [788,831]) (hd : d ∈ [0,8]) (hh : h ∈ [-(9/4096),0]) :
    0 < dot (U v (prototype j)) (relative v (i₀ (prototype j))) -
        dot (U v (prototype j)) (atMark v r d h) := by
  have r0 : ∃ t ∈ ([788,831] : List Cert.Ref.X), eval v t = r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨788,by simp,show ((788:Int):ℝ) = _ by norm_num⟩
    · exact ⟨831,by simp,show ((831:Int):ℝ) = _ by norm_num⟩
  have d0 : ∃ t ∈ ([0,8] : List Cert.Ref.X), eval v t = d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact ⟨0,by simp,show ((0:Int):ℝ) = _ by norm_num⟩
    · exact ⟨8,by simp,show ((8:Int):ℝ) = _ by norm_num⟩
  have h0 : ∃ t ∈ ([-(9/4096),0] : List Cert.Ref.X), eval v t = h := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl
    · exact ⟨-(9/4096),by simp,show -(((9:Int):ℝ)/((4096:Int):ℝ)) = _ by norm_num⟩
    · exact ⟨0,by simp,show ((0:Int):ℝ) = _ by norm_num⟩
  obtain ⟨x,mx,rfl⟩ := r0
  obtain ⟨y,my,rfl⟩ := d0
  obtain ⟨z,mz,rfl⟩ := h0
  have a := clearance
  simp only [screen,List.all_eq_true] at a
  rw [← Solid.dot_diff]
  exact Cert.Expr.pos Cert.realRoot box (a j hj x mx y my z mz)

end
end Bloom.Plan.MeshCert

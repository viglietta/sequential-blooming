import Blooming.CornerBoxSeedSolve
import Blooming.CornerBoxSeedRows
import Blooming.CornerBoxSeedReference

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

open EmitPlane
open Compact.Emit (register)
open Angular.Fan (Profile Window data)
open Scale (kappa)

open Realize (atCorner Legacy Corners)
namespace Sample

variable {X : α → Sample}

theorem endpoint26 (box : Cert.Brackets bounds v) (g : Align ℱ (fun i => (X i).axes) v) :
    Tendsto (fun i => (X i).specimen.node 26) ℱ (𝓝 (atCorner v 26)) := by
  have h : Tendsto (fun i => lift (X i).axes ⟨750,0,0⟩) ℱ (𝓝 (atMark v 750 0 0)) :=
    g.limit box tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  simp only [corner26,Realize.corner26]
  simpa only [atMark,zero_smul,add_zero] using h

theorem endpoint27 (box : Cert.Brackets bounds v) (g : Align ℱ (fun i => (X i).axes) v)
    (taper : Tendsto (fun i => ((X i).seed.taper:ℝ)) ℱ (𝓝 0)) :
    Tendsto (fun i => (X i).specimen.node 27) ℱ (𝓝 (atCorner v 27)) := by
  have c := g.depth.add (taper.smul g.radial)
  rw [zero_smul,add_zero] at c
  apply tend_rows (reference_signs box).2.1 tendsto_const_nhds g.height c
  · rw [(old27 box).2.2]
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun i => ?_
    have t : normalZ v = ((-2,0,15):V) := by
      norm_num [normalZ,pt,vec,Cert.Expr.point,Cert.Expr.eval,Cert.Ref.d0]
    rw [t]
    exact (X i).equation27.2.2.symm
  · rw [(old27 box).1]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (X i).equation27.1.symm)
  · rw [(old27 box).2.1]
    have l := taper.const_mul 750
    rw [mul_zero] at l
    exact l.congr' (Eventually.of_forall fun i => (X i).equation27.2.1.symm)

theorem endpoint28 (box : Cert.Brackets bounds v) (g : Align ℱ (fun i => (X i).axes) v)
    (c : Corners ℱ (fun i => (X i).specimen) v) (l : Tendsto (fun i => (X i).t) ℱ (𝓝 0)) :
    Tendsto (fun i => (X i).specimen.node 28) ℱ (𝓝 (atCorner v 28)) := by
  have small : ∀ᶠ i in ℱ, mag ((X i).ptAt 28) ≤ 15000 := by
    filter_upwards [c.bounded box] with i h
    exact h _ ((X i).valid.table.valid (core_mem _ 28))
  apply tend_rows (reference_signs box).2.2.1 tendsto_const_nhds g.height g.radial
  · rw [(old28 box).2.2]
    apply tendsto_const_nhds.congr'
    filter_upwards [small] with i h
    have t : normalH v = ((0,1,0):V) := by
      norm_num [normalH,pt,vec,Cert.Expr.point,Cert.Expr.eval,Cert.Ref.Tangent.Y]
    rw [t]
    exact ((X i).equation28 h).2.2.symm
  · rw [(old28 box).1]
    apply tendsto_const_nhds.congr'
    filter_upwards [small] with i h
    exact ((X i).equation28 h).1.symm
  · rw [(old28 box).2.1]
    have q := l.sqrt.const_mul 40000
    rw [Real.sqrt_zero,mul_zero] at q
    apply squeeze q
    filter_upwards [small] with i h
    exact ((X i).equation28 h).2.1

theorem endpoint29 (box : Cert.Brackets bounds v) (g : Align ℱ (fun i => (X i).axes) v)
    (l : Tendsto (fun i => (X i).t) ℱ (𝓝 0)) :
    Tendsto (fun i => (X i).specimen.node 29) ℱ (𝓝 (atCorner v 29)) := by
  have cost : Tendsto (fun i => (X i).fan.mass) ℱ (𝓝 0) := by
    have u := (l.pow 3).div_const 4096
    rw [zero_pow (by decide : 3 ≠ 0),zero_div] at u
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun i => (X i).fan.mass_nonneg) (fun i => (X i).profile.small.budget)
  have d := cost.const_mul 18
  have h := cost.const_mul 9
  rw [mul_zero] at d h
  have e : pt v Realize.spine = arm v := by
    rw [Realize.spine,Cert.Ref.Panel.unit_pt,Cert.Ref.Panel.sub_pt,Cert.Ref.Panel.oldE,
      arm,Cert.Ref.Tangent.edge,Cert.Ref.Panel.unit_pt]
  have z : atCorner v 29 = atMark v 830 0 0 := by
    change pt v Cert.Ref.O + ((830:Int):ℝ) • pt v Realize.spine - pt v Cert.Ref.O = _
    rw [e,Int.cast_ofNat,add_sub_cancel_left,atMark,zero_smul,zero_smul,add_zero,add_zero]
  simp only [corner29,z]
  refine g.limit box tendsto_const_nhds (squeeze d ?_) (squeeze h ?_)
  · simp only [sub_zero]
    exact Eventually.of_forall fun i => (X i).depth
  · simp only [sub_zero]
    exact Eventually.of_forall fun i => (X i).height

theorem ends (box : Cert.Brackets bounds v) (g : Align ℱ (fun i => (X i).axes) v)
    (c : Corners ℱ (fun i => (X i).specimen) v) (l : Tendsto (fun i => (X i).t) ℱ (𝓝 0))
    (taper : Tendsto (fun i => ((X i).seed.taper:ℝ)) ℱ (𝓝 0)) :
    ∀ j ∈ [26,27,28,29], Tendsto (fun i => (X i).specimen.node j) ℱ (𝓝 (atCorner v j)) := by
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · exact endpoint26 box g
  · exact endpoint27 box g taper
  · exact endpoint28 box g c l
  · exact endpoint29 box g l

end Sample
end
end Bloom.Plan.MeshCert

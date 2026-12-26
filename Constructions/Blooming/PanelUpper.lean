import Blooming.PanelWork
import Blooming.CornerStartSeparate
import Blooming.PanelB

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Spatial.Panel.Strip Pattern
open Angular.Fan (Axes)
open Trace (Flag)
open Filter Topology
open Realize (members)
open Cert.Ref (bounds)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point} {X : α → Sample}
open Cert.Ref
open Compact.Emit (register)

namespace Contact
variable {x : Sample} {s : Fin (x.specimen.n+16) → Time}
abbrev high (x : Sample) := x.specimen.index .B
abbrev low (x : Sample) := x.specimen.index .a
abbrev headB (x : Sample) := (high x).succ

theorem normalB (x : Sample) :
    x.specimen.body.plane (headB x) = (1/Real.sqrt 5,2/Real.sqrt 5,0) := by
  change x.valid.signs.body.plane (number (Pattern.label .B)) = _
  rw [x.valid.signs.plane_eq,Raw.plane]
  change dir (Target.real ((1,2,0) : Target.PointQ)) = _
  norm_num [Target.real,dir,Spatial.mag,Spatial.sq,dot]
  ring

theorem orientation {p : V} (h : x.specimen.body.onFace (headB x) p) :
    p.1 = 396-2*p.2.1 ∧ 4230 ≤ 30*p.2.1 + p.2.2 := by
  have b := Start.onRaw x (j:=Pattern.label .B) h
  have a := (x.valid.signs.contained p).mp h.1 (Pattern.label .a)
  change dot (Target.real ((1,2,0) : Target.PointQ)) p = ((396:ℚ):ℝ) at b
  change dot (Target.real ((25,-10,-2) : Target.PointQ)) p ≤ ((1440:ℚ):ℝ) at a
  norm_num [dot,Target.real] at a b
  constructor <;> linarith

theorem openB {p : V} (h : x.specimen.body.onFace (headB x) p) :
    x.specimen.body.lift (high x) p = (396 + Real.sqrt 5*p.2.1,0,p.2.2) := by
  have e : x.specimen.body.tree.parent (high x) = number Pattern.H := by
    rw [x.specimen.table.fixed,high,Realize.Data.index,tree_parent];rfl
  have base : x.specimen.body.plane (number Pattern.H) = Start.H ∧
      x.specimen.body.offset (number Pattern.H) = 0 := Start.base x
  rw [Solid.chord h,e,base.1,base.2,show x.specimen.body.plane (high x).succ = _ from normalB x]
  have q := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have l : 0 < Real.sqrt 5 - 2 := by nlinarith only [q,Real.sqrt_nonneg (5:ℝ)]
  have b : Real.sqrt 5 ≠ 0 := by positivity
  have k : 1-2/Real.sqrt 5 ≠ 0 := sub_ne_zero.mpr
    (ne_of_gt ((div_lt_iff₀ (by positivity)).mpr (by linarith)))
  have e₀ : (-2 + Real.sqrt 5)⁻¹ = Real.sqrt 5 + 2 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith only [q]
  ext <;> norm_num [Start.H,dot,(orientation h).1] <;> field_simp <;> ring_nf <;> rw [e₀] <;> ring_nf
  rw [q]
  ring

theorem evaluated (p : V) :
    PanelB.g v (396 + Real.sqrt 5*p.2.1,0,p.2.2) =
      229 * Real.sqrt 5 * (30*p.2.1+p.2.2-4230) / ((450+2*Real.sqrt 5)*Real.sqrt 229) := by
  rw [PanelB.g,PanelB.normal,PanelB.direction,PanelB.base,PanelB.slope]
  norm_num [dot]
  field_simp
  ring

theorem deployedB {p : V} (h : x.specimen.body.onFace (headB x) p)
    (op : s (high x) = Spatial.time.finish) :
    0 ≤ PanelB.g v (Spatial.Panel.place x.specimen.body s (headB x) p) ∧
    PanelB.q v (Spatial.Panel.place x.specimen.body s (headB x) p) = 0 := by
  have e : x.specimen.body.tree.parent (high x) = 0 := by
    rw [x.specimen.table.fixed,high,Realize.Data.index,tree_parent];rfl
  rw [headB,Spatial.Panel.place_step,e,op,Spatial.Panel.place,x.specimen.body.tree.root]
  change 0 ≤ PanelB.g v (x.specimen.body.lift (high x) p) ∧
    PanelB.q v (x.specimen.body.lift (high x) p) = 0
  rw [openB h,evaluated,PanelB.q,PanelB.Y]
  have t := sub_nonneg.mpr (orientation h).2
  exact ⟨by positivity,by simp [dot]⟩

end Contact

end
end Bloom.Plan.MeshCert

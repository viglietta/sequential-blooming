import Blooming.CornerFinishArc

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Target Pattern Filter Topology
open Cert.Ref (bounds node O)
open Cert.Ref.Panel (relative U pt eval)
open Realize (arm tend_dot tend_cross)
open Trace (Flag)
open Compact.Emit (register)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample} {Y : α → Spatial.V}

namespace Finish

variable {x : Sample}
open Realize (Data Fan Shows nominal fold scalar used pivot oldFace main ordinary prototype
  atCorner axisLimit pinLimit)
variable {n : Nat} {z : Flag → ℝ} {l : List Flag} {y : V}
open Spatial.Solid (Setting put)
open Spatial.Panel.Strip (affine_path)
variable {a : Label} {j : Flag}
open Realize (pulse)
variable {σ : Trace.Settings} {m : Half} {s : Piece}

namespace Code
open Cert.Ref (Pt h stop Kc w spin)
open Cert.Ref.Tangent (edge)
open Cert.Ref.Panel (W)
abbrev E := Cert.Ref.X

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def zero : Pt := ⟨0,0,0⟩
theorem pt_zero (v : PhysicalTest.Point) : pt v zero = 0 := by
  norm_num [pt,vec,Cert.Expr.point,Cert.Expr.eval,zero]

def source : Token → Pt
  | .inl k => model k.val - O
  | .inr g =>
    Cert.V.scale (if g.r then 832 else 788) edge +
    Cert.V.scale (if g.d then 8 else -8) (Cert.V.cross (Cert.Ref.unit Cert.Ref.c.N) edge)

theorem pt_source (v : PhysicalTest.Point) (t : Token) : pt v (source t) = target v t := by
  rcases t with k|g
  · rfl
  change pt v (Cert.V.scale (if g.r then 832 else 788) edge +
    Cert.V.scale (if g.d then 8 else -8) (Cert.V.cross (Cert.Ref.unit Cert.Ref.c.N) edge)) =
    radial g • arm v + depth g • originDir v + (0:ℝ) • U v .c
  rw [zero_smul,add_zero,Cert.Ref.Panel.add_pt,Cert.Ref.Panel.scale_pt,
    Cert.Ref.Panel.scale_pt]
  have u : eval v (if g.r then 832 else 788) = radial g := by
    simp [radial];split <;> norm_num [eval,Cert.Expr.eval]
  have d : eval v (if g.d then 8 else -8) = depth g := by
    simp [depth];split <;> norm_num [eval,Cert.Expr.eval]
  rw [u,d]
  rfl

def axis (j : Flag) : Pt :=
  if j = .V ∨ j = .Q then Cert.V.scale (if j = .V then h else stop*Kc) edge
  else if j = .R then zero else w (oldFace j)
def hub (j : Flag) : Pt :=
  if j = .V ∨ j = .Q then zero else node (if j = .R then 17 else pivot j)-O

theorem pt_axis (v : PhysicalTest.Point) (j : Flag) : pt v (axis j) = gear v j := by
  simp only [axis,gear,axisLimit]
  split
  · rw [Cert.Ref.Panel.scale_pt]
    by_cases e : j = .V <;> simp only [Realize.scalar,e,ite_true,ite_false] <;> rfl
  split
  · exact pt_zero _
  rfl

def rotate (j : Flag) (t : E) (p : Pt) := hub j + spin (Cert.V.scale t (axis j)) (p-hub j)

theorem eval_spin (v : PhysicalTest.Point) (u p : Pt) :
    pt v (spin u p) = turn (pt v u) 1 (pt v p) := by
  change pt v p + (((2:Int):ℝ)/(((1:Int):ℝ)+dot (pt v u) (pt v u))) •
    cross (pt v u) (pt v p + cross (pt v u) (pt v p)) = _
  rw [Int.cast_ofNat,Int.cast_one,Spatial.original_turn]

theorem apply_rotate (v : PhysicalTest.Point) (z : Flag → ℝ)
    (j : Flag) (t : E) (p : Pt) (q : eval v t = z j) :
    pt v (rotate j t p) = reference v z j (pt v p) := by
  rw [rotate,Cert.Ref.Panel.add_pt,eval_spin,Cert.Ref.Panel.scale_pt,turn_scale,one_mul,
    Cert.Ref.Panel.sub_pt,q,pt_axis]
  simp only [reference,gear,hub]
  split
  · rw [pt_zero,zero_add,sub_zero,turn_scale]
  have r : pt v (node (if j = .R then 17 else pivot j) - O) = pinLimit v j := by
    unfold pinLimit
    split <;> rfl
  rw [r]
  rfl

end Code
end Finish
end
end Bloom.Plan.MeshCert

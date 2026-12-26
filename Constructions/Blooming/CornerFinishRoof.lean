import Blooming.CornerFinishPay
import Blooming.CornerFinishAbove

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
namespace Chain
open Past (Front sumAt blendAt)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

abbrev idxA (x : Sample) := x.specimen.index .A
theorem parentA (x : Sample) : (body x).tree.parent (idxA x) = number (n:=N x) Pattern.H := by
  erw [x.valid.table.fixed,idxA,Data.index,Pattern.tree_parent]
  rfl

theorem roofA (x : Sample) :
    real ((Start.raw x).normal (Pattern.label .A)) = roof := by
  change real ((-1,2,0):PointQ) = roof
  norm_num [real,roof]

theorem originA (x : Sample) : (body x).onFace (idxA x).succ (origin x) :=
  Realize.support x.specimen (k:=2) (f:=some .A) (by decide)
theorem originP (x : Sample) : (body x).onFace (idxP x).succ (origin x) :=
  Realize.support x.specimen (k:=2) (f:=some .P) (by decide)
theorem originH (x : Sample) : (body x).onFace ((body x).tree.parent (idxA x)) (origin x) := by
  rw [parentA]
  exact Realize.support x.specimen (k:=2) (f:=none) (by decide)

theorem cap (x : Sample) {y : V} (e : (body x).contains y) : dot roof (y-origin x) ≤ 0 := by
  have d := Start.onRaw (x:=x) (j:=Pattern.label .A) (originA x)
  rw [roofA] at d
  rw [dot_minus,d]
  have h := e (number (n:=N x) (Pattern.label .A))
  erw [x.valid.signs.plane_eq,x.valid.signs.offset_eq,Raw.plane_dot,Raw.level,roofA] at h
  exact sub_nonpos.mpr (le_of_mul_le_mul_left h (x.valid.signs.factor_pos _))

def vertical : V := (0,0,1)
theorem upright (x : Sample) : ∃ k : ℝ, ((body x).hinge (idxA x)).w = k • vertical := by
  let w := ((body x).hinge (idxA x)).w
  have e : cross w vertical = 0 := by
    apply axis_of_faces
    · change dot ((body x).plane (number (Pattern.label .A))) _ = _
      rw [x.valid.signs.plane_eq,Raw.plane_dot,roofA]
      norm_num [vertical,roof,dot]
    · rw [parentA,(Start.base x).1]
      norm_num [vertical,Start.H,dot]
  have a : w.1 = 0 := by simpa [cross,vertical] using congrArg (fun v : V => v.2.1) e
  have b : w.2.1 = 0 := by simpa [cross,vertical] using congrArg Prod.fst e
  refine ⟨w.2.2,?_⟩
  change w = _
  ext <;> simp [vertical,a,b]

theorem highA (x : Sample) (y : V) (t : ℝ) :
    (((body x).hinge (idxA x)).act t y-origin x).2.2 = (y-origin x).2.2 := by
  obtain ⟨k,h⟩ := upright x
  have e := Solid.dot_act (d:=body x) (i:=idxA x) h y t
  simpa [dot,vertical] using congrArg (fun r => r - (origin x).2.2) e

end Chain
end Finish
end
end Bloom.Plan.MeshCert

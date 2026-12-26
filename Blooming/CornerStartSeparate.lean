import Blooming.CornerStartDual

namespace Bloom.Plan.MeshCert
noncomputable section
open Spatial Pattern Target Filter Topology
open Trace (Flag)
open Compact.Emit (register)
open Angular.Fan (Axes Window)
open Realize (mag_nn mag_add mag_sub)
open Spatial.Branch (drift finish)
variable {α : Type} {ℱ : Filter α} {v : PhysicalTest.Point}
variable {X : α → Sample}

namespace Start

variable {x : Sample}
open Angular.Fan (normal endNormal)

theorem base (x : Sample) : (body x).plane (number Pattern.H) = H ∧
    (body x).offset (number Pattern.H) = 0 := by
  rw [x.valid.signs.plane_eq,x.valid.signs.offset_eq,Raw.plane,Hplane,Raw.level]
  change dir H = H ∧ _ * ((0:ℚ):ℝ) = _
  exact ⟨Realize.unit_dir (by norm_num [H,Spatial.sq,dot]),by rw [Rat.cast_zero,mul_zero]⟩

theorem up (x : Sample) : (body x).plane (idxZ x).succ = dir z := by
  change (body x).plane (number (Pattern.label .Z)) = _
  rw [x.valid.signs.plane_eq,Raw.plane,Zplane]

theorem chordZ {y : V} (t : (body x).onFace (idxZ x).succ y) :
    (body x).lift (idxZ x) y = y + (-dot H y) • (dir z + H) := by
  have e : (body x).tree.parent (idxZ x) = number Pattern.H := by
    rw [x.valid.table.fixed,idxZ,tree_parent];rfl
  have q : dot (dir z) H = 0 := by rw [dir,dot_left];norm_num [z,H,dot]
  rw [Solid.chord t,e,(base x).1,(base x).2,up,q,add_zero,div_one,zero_sub]

theorem Dual.above (l : Dual (s x) (u x)) {y : V}
    (t : (body x).onFace (idxZ x).succ y)
    (g : 0 ≤ dot (u x) ((body x).lift (idxZ x) y-corner x)) :
    (body x).lift (idxZ x) y = y := by
  obtain ⟨a,b,c⟩ := htz x
  obtain ⟨i,_,j⟩ := within (x:=x) t.1
  have e := onRaw x (j:=Pattern.label .Z) t
  rw [Zplane] at e
  change dot z y = ((-1/1000:ℚ):ℝ) at e
  simp only [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,neg_div] at e
  rw [chordZ t,add_sub_right_comm] at g
  have p : dot H (y-corner x) = dot H y := by rw [dot_minus,a,sub_zero]
  have r : dot H (y-corner x) = 0 :=
    l.avoid (by rw [dot_minus,c,sub_zero];exact j) (p.trans_le i)
      (by rw [dot_minus,b,e,sub_self]) (by rw [p];exact g)
  rw [chordZ t,←p,r,neg_zero,zero_smul,add_zero]

end Start
end
end Bloom.Plan.MeshCert

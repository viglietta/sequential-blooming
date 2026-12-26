import Blooming.CornerFinishReach
import Blooming.CornerFinishPlanar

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
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace PostT

theorem faceC (x : Sample) :
    (body x).tree.parent (head x) = Panel.Strip.wall (N x) := by
  erw [x.valid.table.fixed,head,Data.index,Pattern.tree_parent]
  rfl

theorem before (x : Sample) {k : Token} (u : k = .inl 6 ∨ k = .inl 23) :
    dot ((body x).plane (first x).succ) ((body x).lift (head x) (sample x k)) <
      (body x).offset (first x).succ := by
  have a : (body x).onFace (head x).succ (sample x k) := by
    rcases u with rfl|rfl
    · exact Realize.support x.specimen (k:=6) (f:=some .T) (by decide)
    exact Realize.support x.specimen (k:=23) (f:=some .T) (by decide)
  have b : (body x).onFace ((body x).tree.parent (head x)) (sample x k) := by
    rw [faceC]
    rcases u with rfl|rfl
    · exact Realize.support x.specimen (k:=6) (f:=some .C) (by decide)
    exact Realize.support x.specimen (k:=23) (f:=some .C) (by decide)
  have g : (body x).lift (head x) (sample x k) = sample x k :=
    (body x).fixes (head x) _ a.2 b.2 1
  rw [g]
  change dot ((body x).plane (number (Pattern.label .Q))) _ <
    (body x).offset (number (Pattern.label .Q))
  rw [x.valid.signs.plane_eq,x.valid.signs.offset_eq]
  rcases u with rfl|rfl
  · exact x.valid.signs.strict (core_mem (N x) 6) (f:=Pattern.label .Q)
      (by simp [core,Pattern.fixed,corners,Pattern.label,Pattern.W])
  exact x.valid.signs.strict (core_mem (N x) 23) (f:=Pattern.label .Q)
    (by simp [core,Pattern.fixed,corners,Pattern.label])

theorem row0 (x : Sample) : (body x).offset (first x).succ = 0 := by
  change (body x).offset (number (Pattern.label .Q)) = 0
  rw [x.valid.signs.offset_eq,Raw.level]
  change _ * ((0:ℚ):ℝ) = 0
  rw [Rat.cast_zero,mul_zero]

attribute [local irreducible] reference target
set_option maxHeartbeats 420000
theorem height_cap (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v) :
    ∀ᶠ i in ℱ, ∀ p, (body (X i)).onFace (head (X i)).succ p →
      dot ((body (X i)).plane (first (X i)).succ) ((body (X i)).lift (head (X i)) p) <
        (body (X i)).offset (first (X i)).succ := by
  have a := Sample.strip.child box h.align.height
  have g := step h box (fun _ => 1) (j:=.T) (by decide) (sample_limit h box (.inl 22))
  have m₁ := beneath box
  unfold atEnd at m₁
  filter_upwards [(tend_dot a g).eventually (gt_mem_nhds m₁)] with i b p hp
  let d := body (X i)
  let m := first (X i)
  let j := head (X i)
  have e : d.onFace (number (Pattern.label .T)) p := hp
  have c : Linear (fun _ => d.offset m.succ) := ⟨0,d.offset m.succ,by intro;simp [dot]⟩
  have r : Linear (fun y => dot (d.plane m.succ) (d.lift j y)) :=
    affine_path d (fun _ => time.finish) [j] _
  obtain ⟨k,u,z⟩ := least e (c.minus r)
  apply sub_pos.mp
  apply lt_of_lt_of_le _ z
  apply sub_pos.mpr
  have l := top_bound u
  simp only [top,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl
  · exact before _ (.inl rfl)
  · rw [show d.offset m.succ = 0 from row0 _]
    exact b
  exact before _ (.inr rfl)

end PostT
end Finish
end
end Bloom.Plan.MeshCert

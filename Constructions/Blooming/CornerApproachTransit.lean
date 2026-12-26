import Blooming.CornerApproachSetting
import Blooming.CornerFinishExit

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

namespace Transit
variable {p : ClockAt x}

def Away (x : Sample) (σ : Trace.Settings) (j : Flag) :=
  ∀ p : ClockAt x, Fixed x σ p → increase (body x) p (x.specimen.index j)
    time.start time.finish

def early (σ : Trace.Settings) (a : Label) :=
  decide (a ≠ some .Q) && (steps a).all (fun k => !(σ k))

theorem initial (s : Fixed x σ p) (z : (body x).Point) (a : early σ (mark x z) = true) :
    (body x).motion.place p z = z.p := by
  rw [early,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
  let b := mark x z
  have h : b ≠ some .guard := fun e =>
    (by decide : some Flag.guard ∉ labels) (e ▸ (all_marks x z : b ∈ labels))
  have pos : z.face = number (n:=N x) (b.map Sum.inl) := eq_parent b a.1 rfl
  have r : (body x).tree.path z.face = (steps b).map x.specimen.index := by
    rw [pos,x.valid.table.fixed,tree_path]
    clear pos
    clear_value b
    cases b with
    | none => rfl
    | some g =>
      have e : g ≠ .guard := fun u => h (congrArg some u)
      simp [route,e,steps,Function.comp_def]
      rfl
  refine (depends (d:=body x) (s:=p) (v:=time.rest (folded _))
    (l:=(body x).tree.path z.face) ?_ z.p).trans ((body x).action.folded_place _ _)
  intro i hi
  rw [r] at hi
  obtain ⟨f,q,rfl⟩ := List.mem_map.mp hi
  have k : σ f = false := by simpa using a.2 f q
  rw [s,k]
  rfl

def Lifted (x : Sample) (p : ClockAt x) (j : Flag) (y : (body x).Point) :=
  let d := body x
  let k := x.specimen.index j
  ∃ v, dot (d.plane k.succ) v = d.offset k.succ ∧
    dot (d.plane (d.tree.parent k)) v ≤ d.offset (d.tree.parent k) ∧
    ∀ t : Time, loc p k y t = (d.hinge k).act t.val v

theorem clear_lift {y z : (body x).Point} (u : Lifted x p j y)
    (mov : Moves p (x.specimen.index j) y)
    (a : dot ((body x).plane (x.specimen.index j).succ) ((body x).motion.place p z) ≤
      (body x).offset (x.specimen.index j).succ)
    (t : Time) (pos : 0 < t.val) :
    loc p (x.specimen.index j) y t ≠ (body x).motion.place p z := by
  obtain ⟨v,r,c,g⟩ := u
  have h : ((body x).hinge (x.specimen.index j)).act 0 v ≠
      ((body x).hinge (x.specimen.index j)).act 1 v := by
    intro f
    apply mov
    rw [g,g]
    exact f
  have w := (Chain.out (i:=x.specimen.index j) r c pos).2 h
  intro hit
  rw [g t] at hit
  exact w.not_ge ((congrArg (dot ((body x).plane (x.specimen.index j).succ)) hit).trans_le a)

theorem account {l : List Band}
    (e : j ≠ .guard) (h : ∀ u ∈ l, real u x σ j)
    (a : ∀ b ∈ labels, j ∈ steps b → ∀ c ∈ labels, j ∉ steps c →
      settled l (b,c) = true ∨ early σ c = true)
    (b : ∀ p, Fixed x σ p → ∀ y, j ∈ steps (mark x y) → Lifted x p j y) :
    Away x σ j := by
  intro p hp
  apply (split_time _ _).mpr
  intro t pos _ y z mov still
  have u : j ∈ steps (mark x y) := by
    apply (reflected x y e).mp
    by_contra w
    exact mov ((stationary _ _ w _).trans (stationary _ _ w _).symm)
  have v : j ∉ steps (mark x z) := fun m => still ((reflected x z e).mpr m)
  rcases a _ (all_marks x y) u _ (all_marks x z) v with k|k
  · exact solved h k p hp y z rfl rfl mov still t pos
  exact clear_lift (b p hp y u) mov (z:=z) (by rw [initial hp z k]; exact z.mem.1 _) t pos

end Transit
end Finish
end
end Bloom.Plan.MeshCert

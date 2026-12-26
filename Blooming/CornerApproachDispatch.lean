import Blooming.CornerApproachTransit
import Blooming.CornerApproachWing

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
open Chain
variable {p : ClockAt x}

def Safe (x : Sample) (p : ClockAt x) (j : Flag) :=
  increase (body x) p (x.specimen.index j) time.start time.finish

def TipsAt (x : Sample) (p : ClockAt x) (j : Flag) :=
  ∀ t : Time, 0 < t.val → Tips (body x) (put p (x.specimen.index j) t)

def Short (x : Sample) (σ : Trace.Settings) (j : Flag) :=
  PartialPair x σ j false (some .a) ∧ PartialPair x σ j false (some .B)

theorem remote (u : Short x σ j) (q : Fixed x σ p) (r : TipsAt x p j)
    {k : Label} (e : k = some .a ∨ k = some .B) : Separate x p j (some .Q,k) := by
  intro y z hy hz _ still t pos hit
  by_cases b : face (n:=N x) y.face = Pattern.W
  · apply r t pos y z
    · rw [←number_face (n:=N x) y.face,b]
    · rcases e with rfl|rfl
      · exact .inl (eq_face .a (by decide) hz)
      exact .inr (eq_face .B (by decide) hz)
    exact hit.trans (stationary _ _ still t).symm
  have f : Part false (face (n:=N x) y.face) := ⟨hy,by simp [b]⟩
  rcases e with rfl|rfl
  · exact u.1 p q y z f hz still t hit
  exact u.2 p q y z f hz still t hit

theorem reduce {l : List Band} (q : Fixed x σ p) (e : j ≠ .guard)
    (h : ∀ u ∈ l, real u x σ j) (remaining : ∀ k ∈ residual l j, Separate x p j k) :
    Safe x p j := by
  apply (split_time _ _).mpr
  intro t pos _ y z move still hit
  let key := (mark x y,mark x z)
  have a : j ∈ steps key.1 := by
    apply (reflected x y e).mp
    by_contra h
    exact move ((stationary _ _ h _).trans (stationary _ _ h _).symm)
  have b : j ∉ steps key.2 := fun m => still ((reflected x z e).mpr m)
  have k : Separate x p j key := by
    by_cases d : immediate j key = true
    · intro y z hy hz move _ t pos
      rw [immediate,decide_eq_true_eq] at d
      obtain ⟨u,r,a,f⟩ := d
      have m : y.face = (x.specimen.index j).succ := eq_face j u (hy.trans a)
      have n : z.face = (body x).tree.parent (x.specimen.index j) := by
        erw [x.valid.table.fixed,Data.index,Pattern.tree_parent,Pattern.parent,ite_eq_right e]
        exact eq_parent _ r (hz.trans f)
      exact direct _ m n move t pos
    by_cases u : settled l key = true
    · exact solved h u p q
    apply remaining
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨all_marks x y,all_marks x z⟩,?_⟩
    simp [a,b,d,u]
  exact k y z rfl rfl move still t pos hit

def Quiet (x : Sample) (j : Flag) :=
  ∀ y, (body x).onFace (x.specimen.index .Z).succ y →
    dot ((body x).plane (x.specimen.index j).succ)
      ((body x).lift (x.specimen.index .Z) y) ≤ (body x).offset (x.specimen.index j).succ

theorem confined (q : Fixed x σ p) (e : σ .Z = true)
    (b : Quiet x j) {z : (body x).Point}
    (k : early σ (mark x z) = true ∨ mark x z = some .Z) :
    dot ((body x).plane (x.specimen.index j).succ) ((body x).motion.place p z) ≤
      (body x).offset (x.specimen.index j).succ := by
  rcases k with k|k
  · rw [initial q z k]
    exact z.mem.1 _
  have f : z.face = (x.specimen.index .Z).succ := eq_face .Z (by decide) k
  have zf : (body x).onFace (x.specimen.index .Z).succ z.p := f ▸ z.mem
  change dot _ ((body x).action.place p ((body x).tree.path z.face) _) ≤ _
  have z0 : z.face = number (n:=N x) (Pattern.label .Z) := f
  erw [z0,x.valid.table.fixed,tree_path]
  change dot _ (((body x).hinge (x.specimen.index .Z)).act
    (p (x.specimen.index .Z)).val z.p) ≤ _
  rw [q,e]
  exact b z.p zf

end Transit
end Finish
end
end Bloom.Plan.MeshCert

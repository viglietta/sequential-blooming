import Blooming.CornerFinishSupport
import Blooming.CornerFinishDispatch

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

def Fixes (j : Flag) (k : Fin 30) :=
  j ≠ .guard ∧ Realize.on (some j) k.val ∧ Realize.on (Pattern.parentFlag j) k.val
instance (j : Flag) (k : Fin 30) : Decidable (Fixes j k) := by unfold Fixes;infer_instance

theorem Fixes.fixed {k : Fin 30} (q : Fixes j k) (d : Data) (t : ℝ) :
    (d.body.hinge (d.index j)).act t (d.node k.val) = d.node k.val := by
  apply d.body.fixes
  · exact (Realize.support d q.2.1).2
  rw [d.table.fixed,Data.index,Pattern.tree_parent,Pattern.parent,ite_eq_right q.1]
  exact (Realize.support d q.2.2).2

theorem anchored_path {k : Fin 30} (h : a ≠ some .Q)
    (q : ∀ l ∈ steps a, Fixes l k) (x : Sample) : Stays x σ j a (.inl k) := by
  intro p _ y hy t
  let d := x.specimen
  have pos : y.face = number (n:=N x) (a.map Sum.inl) := eq_parent a h hy
  have r : (body x).tree.path y.face = (steps a).map d.index := by
    rw [pos,x.valid.table.fixed,tree_path]
    cases a with
    | none => rfl
    | some g =>
      have e : g ≠ .guard := by
        intro z
        subst g
        exact (q _ List.mem_cons_self).1 rfl
      simp [route,e,steps,Function.comp_def]
      rfl
  rw [Solid.world,r]
  let u := put (time.rest p) (d.index j) t
  change d.body.action.place u ((steps a).map d.index) (d.node k.val) = _
  generalize steps a = l at q ⊢
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (d.body.hinge (d.index i)).act (u (d.index i)).val
      (d.body.action.place u (l.map d.index) (d.node k.val)) = _
    have b : d.body.action.place u (l.map d.index) (d.node k.val) = d.node k.val :=
      ih (fun z hz => q z (List.mem_cons_of_mem i hz))
    rw [b]
    exact (q i List.mem_cons_self).fixed d _

end Finish
end
end Bloom.Plan.MeshCert

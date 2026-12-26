import Blooming.CornerFinishCaps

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

def special (j : Flag) := j = .T ∨ j = .Z
instance (j : Flag) : Decidable (special j) := by unfold special; infer_instance

theorem at_cap (d : Data) (z : Flag → ℝ) {j : Flag} (a : special j) (p : V) :
    d.actual z j p = d.node (pivot j) +
      turn (d.body.hinge (d.index j)).w (z j) (p - d.node (pivot j)) := by
  have e : (d.body.hinge (d.index j)).act (z j) (d.node (pivot j)) = d.node (pivot j) := by
    apply d.body.fixes
    · exact (Realize.support d (f:=some j) (k:=pivot j)
        (by rcases a with rfl|rfl <;> decide)).2
    have g : j ≠ .guard := by rcases a with rfl|rfl <;> decide
    rw [d.table.fixed,Data.index,Pattern.tree_parent,Pattern.parent,ite_eq_right g]
    exact (Realize.support d (f:=Pattern.parentFlag j) (k:=pivot j)
      (by rcases a with rfl|rfl <;> decide)).2
  rw [Data.actual]
  conv => rhs;lhs;rw [← e]
  rw [Hinge.act,Hinge.act,add_assoc]
  congr 1
  rw [←turn_plus,add_comm (d.node (pivot j) - _),sub_add_sub_cancel]

theorem cap_axis (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    {j : Flag} (a : special j) :
    Tendsto (fun i => ((F X i).body.hinge ((F X i).index j)).w) ℱ (𝓝 (axisLimit v j)) := by
  have g : j ≠ .guard := by rcases a with rfl|rfl <;> decide
  have nz : j ≠ .R := by rcases a with rfl|rfl <;> decide
  have e (d : Data) : (d.body.hinge (d.index j)).w =
      vector (d.plane (some j)) (d.plane (Pattern.parentFlag j)) := by
    change vector (d.body.plane _) (d.body.plane (d.body.tree.parent (d.index j))) = _
    rw [d.table.fixed,Data.index,Pattern.tree_parent,Pattern.parent,ite_eq_right g]
    rfl
  have t : Tendsto (fun i => (F X i).plane (some j)) ℱ (𝓝 (U v (oldFace j))) := by
    rcases a with rfl|rfl
    · exact Realize.cap_normal (h.legacy box).corners box (f:=.T) (.inl rfl)
    · exact Realize.cap_normal (h.legacy box).corners box (f:=.Z) (.inr rfl)
  have q := (h.legacy box).normal box (j:=Pattern.parentFlag j)
    (by rcases a with rfl|rfl <;> simp [ordinary,Pattern.parentFlag,used])
  rw [show prototype (Pattern.parentFlag j) = Cert.Ref.parent (oldFace j) by
    rcases a with rfl|rfl <;> rfl] at q
  simp only [e,axisLimit,ite_eq_right nz,Cert.Ref.Panel.w_pt]
  exact Realize.tend_vector t q (Realize.divisor_positive box _).ne'

def reference (v : PhysicalTest.Point) (z : Flag → ℝ) (j : Flag) :=
  if j = .V ∨ j = .Q then turn (arm v) (z j * scalar j v) else fold v z j

theorem step (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (z : Flag → ℝ) {j : Flag} (a : j ≠ .guard) (b : Tendsto Y ℱ (𝓝 y)) :
    Tendsto (fun i => (F X i).actual z j (Y i)) ℱ (𝓝 (reference v z j y)) := by
  unfold reference
  have k := full h box
  split
  next r => exact k.step z r b
  next r =>
    by_cases d : special j
    · simp only [at_cap _ z d]
      exact (k.fixed.pin j).add (Realize.rotation (cap_axis h box d) (z j)
        (b.sub (k.fixed.pin j)))
    have u : used j := by cases j <;> simp_all [used,special]
    exact k.fixed.step z u b

theorem travel (h : Past.Limits ℱ X v) (box : Cert.Brackets bounds v)
    (z : Flag → ℝ) (a : Flag.guard ∉ l) (b : Tendsto Y ℱ (𝓝 y)) :
    Tendsto (fun i => (F X i).follow z l (Y i)) ℱ (𝓝 (l.foldr (reference v z) y)) := by
  induction l generalizing Y y with
  | nil => exact b
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at a
    have m := a
    exact step h box z (Ne.symm m.1) (ih m.2 b)

end Finish
end
end Bloom.Plan.MeshCert

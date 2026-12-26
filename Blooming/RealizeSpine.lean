import Blooming.RealizeTail
import Blooming.RealizeCuts

namespace Bloom.Realize.Data
noncomputable section
open Trace (Flag)
open Spatial
variable (D : Data)

def tail : List (Fin (D.n + 16)) :=
  ((Pattern.segment (n:=D.n) D.n le_rfl) ++ [Sum.inl Flag.guard]).map Pattern.idx

theorem cost_nn : 0 ≤ budget D.body D.tail := by
  have h (l : List (Fin (D.n+16))) : 0 ≤ budget D.body l := by
    induction l with
    | nil => simp [budget]
    | cons i l ih =>
      change 0 ≤ cost (D.body.hinge i) + budget D.body l
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mag_nn _))
        (add_nonneg zero_le_one (mag_nn _))) ih
  exact h _

theorem prefix_iso (z : Flag → ℝ) (l : List Flag) (x y : V) :
    mag (D.follow z l x-D.follow z l y) = mag (x-y) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change mag ((D.body.hinge (D.index j)).act _ (D.follow z l x) -
      (D.body.hinge (D.index j)).act _ (D.follow z l y)) = _
    rw [mag,Hinge.distance]
    exact ih

theorem guard_path :
    D.body.tree.path (D.face .guard) = D.body.tree.path (D.face .Q) ++ D.tail := by
  change D.body.tree.path (Pattern.number Pattern.W) =
    D.body.tree.path (Pattern.number (Pattern.label .Q)) ++ D.tail
  rw [D.table.fixed,Pattern.tree_path,Pattern.tree_path]
  simp [Pattern.route,Pattern.spine,tail]

theorem tail_distance (k : Fin 5) {z : Flag → ℝ} {s : Fin (D.n+16) → Time}
    (h : Shows D z s) (x : V) :
    dist (D.body.world s (D.face (branch k)) x)
      (D.follow z (Pattern.fixedRoute .Q) x) ≤ budget D.body D.tail * (1+mag x) := by
  have q := D.on_route s z h .Q (by decide)
  by_cases g : k = 0
  · rw [branch,ite_eq_left g,q,dist_self]
    exact mul_nonneg D.cost_nn (add_nonneg zero_le_one (mag_nn _))
  rw [branch,ite_eq_right g,Solid.world,D.guard_path,Action.append]
  change dist (D.body.world s (D.face .Q) (D.body.action.place _ _ _)) _ ≤ _
  rw [q]
  apply (dist_le_mag ..).trans
  rw [D.prefix_iso]
  exact chain_motion ..

theorem fan_fixed (j : Flag) (e : j = .V ∨ j = .Q) (t : ℝ) :
    (D.body.hinge (D.index j)).act t (D.node 26) = D.node 26 := by
  apply D.body.fixes
  · have m : on (some j) 26 := by rcases e with rfl|rfl <;> decide
    exact (support D m).2
  have f : j ≠ .guard := by rcases e with rfl|rfl <;> decide
  have m : on (Pattern.parentFlag j) 26 := by rcases e with rfl|rfl <;> decide
  rw [D.table.fixed,index,Pattern.tree_parent,Pattern.parent,ite_eq_right f]
  exact (support D m).2

theorem at_fan (z : Flag → ℝ) (j : Flag) (e : j = .V ∨ j = .Q) (p : V) :
    D.actual z j p = D.node 26 +
      turn (D.body.hinge (D.index j)).w (z j) (p - D.node 26) := by
  have a := D.fan_fixed j e (z j)
  rw [actual]
  conv => rhs;lhs;rw [← a]
  rw [Hinge.act,Hinge.act,add_assoc]
  congr 1
  rw [←turn_plus,add_comm (D.node 26 - _),sub_add_sub_cancel]

theorem material (k : Fin 5) (j : Nat) (m : j ∈ patchIds k) :
    D.body.onFace (D.face (branch k)) (D.node j) := by
  apply (D.table.meets (Pattern.core_mem ..) (Pattern.label (branch k))).mpr
  by_cases h : k = 0
  · simp only [patchIds,left,right,upper,lower,ite_eq_left h,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;>
      simp [Pattern.corners,Pattern.core,Pattern.fixed,Pattern.W,branch,h]
  · simp only [patchIds,left,right,upper,lower,ite_eq_right h,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;>
      simp [Pattern.corners,Pattern.core,Pattern.fixed,Pattern.W,branch,h]

end
end Bloom.Realize.Data

import Blooming.PanelEnd
import Blooming.RealizeSpine

namespace Bloom.Realize.Data
open Spatial Spatial.Panel Spatial.Panel.Strip Pattern
open Trace (Flag)
noncomputable section
variable {n : Nat} (D : Data) {z : Flag → ℝ} {s : Fin (D.n+16) → Time}

theorem stretch {j k : Nat} (h : j ≤ k) (e : k ≤ n) :
    ∃ l, Pattern.segment k e = Pattern.segment j (h.trans e) ++ l := by
  induction h with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | @step k t ih =>
    obtain ⟨l,r⟩ := ih (by omega)
    rw [Pattern.segment,r,List.append_assoc]
    exact ⟨_,rfl⟩

theorem partial_path {f : Fin (D.n+17)} (h : member f) :
    ∃ a b, D.body.tree.path f = D.body.tree.path (D.face .Q) ++ a ∧ D.tail = a ++ b := by
  rcases h with ⟨j,e,rfl⟩|rfl
  · obtain ⟨l,t⟩ := stretch e (Nat.le_refl _)
    refine ⟨(Pattern.segment j e).map idx, (l ++ [Sum.inl Flag.guard]).map idx,?_,?_⟩
    · change D.body.tree.path (Pattern.number (F j e)) =
        D.body.tree.path (Pattern.number (label .Q)) ++ _
      rw [D.table.fixed,tree_path,tree_path,route_F,Pattern.spine,List.map_append]
      rfl
    · rw [tail,t,List.append_assoc,List.map_append]
  exact ⟨D.tail,[],D.guard_path,(List.append_nil _).symm⟩

theorem shrink {f : Fin (D.n+17)} (h : member f) (u : Shows D z s) (x : V) :
    mag (place D.body s f x - D.follow z (fixedRoute .Q) x) ≤
      budget D.body D.tail * (1+mag x) := by
  obtain ⟨a,b,p,r⟩ := D.partial_path h
  rw [place,p,Action.append]
  change mag (D.body.world s (D.face .Q) (D.body.action.place s a x) - _) ≤ _
  rw [D.on_route s z u .Q (by decide),D.prefix_iso]
  apply (chain_motion ..).trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg zero_le_one (mag_nn _))
  rw [r,budget,budget,List.map_append,List.sum_append]
  apply le_add_of_nonneg_right
  exact List.sum_nonneg (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (mul_nonneg (by norm_num) (mag_nn _)) (add_nonneg zero_le_one (mag_nn _)))

theorem drift {f : Fin (D.n+17)} (h : member f) (u : Shows D z s) (w x : V) :
    dot w (place D.body s f x) ≤ dot w (D.follow z (fixedRoute .Q) x) +
      mag w * (budget D.body D.tail * (1+mag x)) := by
  rw [add_comm (dot w _),←sub_le_iff_le_add,←dot_minus]
  exact (mag_dot ..).trans (mul_le_mul_of_nonneg_left (D.shrink h u x) (mag_nn _))

end
end Bloom.Realize.Data

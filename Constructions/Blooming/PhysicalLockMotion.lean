import Blooming.PhysicalLockRead

namespace Bloom.PhysicalLock
noncomputable section
open Spatial
variable {n : Nat} (d : Solid n) {u : ℝ → Fin n → Time}

theorem act_cont (h : Hinge) {a : ℝ → ℝ} {v : ℝ → V}
    (p : Continuous a) (q : Continuous v) : Continuous (fun t => h.act (a t) (v t)) :=
  by
    unfold Hinge.act
    apply Continuous.add continuous_const
    have z : Continuous (fun t => (a t, v t - h.origin)) := by fun_prop
    have hm := (turn_continuous h.w).comp z
    simp only [Function.comp_def] at hm
    exact hm

theorem world_cont (h : ∀ i, Continuous fun t => (u t i).val) (a : Fin (n+1)) (p : V) :
    Continuous (fun t => d.world (u t) a p) := by
  unfold Solid.world
  induction d.tree.path a with
  | nil => exact continuous_const
  | cons i l ih => exact act_cont _ (h i) ih

private theorem inverse_cont (h : ∀ i, Continuous fun t => (u t i).val)
    (l : List (Fin n)) {x : ℝ → V} (f : Continuous (fun t => d.action.place (u t) l (x t))) :
    Continuous x := by
  induction l with
  | nil => exact f
  | cons i l ih =>
    apply ih
    have c := act_cont (d.hinge i) (h i).neg f
    change Continuous (fun t => (d.hinge i).act (-(u t i).val)
      ((d.hinge i).act (u t i).val (d.action.place (u t) l (x t)))) at c
    have e (t : ℝ) (p : V) : (d.hinge i).act (-(u t i).val) ((d.hinge i).act (u t i).val p) = p :=
      by simpa only [neg_neg] using (d.hinge i).undo (-(u t i).val) p
    simpa only [e] using c

theorem relative_cont (h : ∀ i, Continuous fun t => (u t i).val) (a b : Fin (n+1)) (p : V) :
    Continuous (fun t => d.relative (u t) a b p) := by
  apply inverse_cont d h (d.tree.path b)
  change Continuous (fun t => d.world (u t) b (d.relative (u t) a b p))
  simp only [Solid.common]
  exact world_cont d h a p

theorem sweep_cont (x : Pose n) (i : Fin n) {w : ℝ → Time}
    (h : Continuous fun t => (w t).val) (j : Fin n) :
    Continuous fun t => (time.sweep x i (w t) j).val := by
  by_cases l : j = i
  · cases e : x i
    · simpa only [Clock.sweep,l,e,ite_true,Bool.false_eq_true,ite_false] using h
    · simp only [Clock.sweep,l,e,ite_true,time]
      exact Continuous.sub continuous_const h
  · simp only [Clock.sweep,ite_eq_right l]
    exact continuous_const

end
end Bloom.PhysicalLock
